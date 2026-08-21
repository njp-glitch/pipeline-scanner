#!/usr/bin/env python
"""
Pipeline Infrastructure Checker -- Streamlit app.

Upload a proposed pipeline route (a LineString placemark) OR an area of
interest (a Polygon placemark) as a KMZ/KML -- the kind Google Earth Pro
exports -- pick a search radius and which feature types to look for, click
Generate, and download an annotated KMZ showing existing power lines,
substations, and other pipelines that are nearby or crossing/inside.

Data comes from OpenStreetMap via the Overpass API (the same data
openinframap.org is built from), so the deployment host must be able to make
outbound HTTPS calls to overpass-api.de.

This single file bundles both the geospatial logic and the UI so it can be
deployed as one Streamlit entry point with no local imports.
"""

import hashlib
import html
import json
import math
import os
import re
import tempfile
import time
import zipfile

import folium
import requests
import simplekml
import streamlit as st
from pyproj import Geod, Transformer
from shapely.geometry import LineString, Point, Polygon, box
from shapely.ops import transform as shp_transform
from streamlit_folium import st_folium

# --------------------------------------------------------------------------
# constants
# --------------------------------------------------------------------------

HEADERS = {"User-Agent": "InfraCheckTool/1.0 (pipeline-planning use)"}
OVERPASS_MIRRORS = [
    "https://overpass-api.de/api/interpreter",
    "https://lz4.overpass-api.de/api/interpreter",
    "https://overpass.kumi.systems/api/interpreter",
]

# Network behaviour. The first two mirrors above are the same operator, so on a
# network that can't reach overpass-api.de neither one helps -- kumi.systems is
# there to be an actually independent fallback.
PREFLIGHT_TIMEOUT_S = 30       # quick "can we reach Overpass at all?" probe.
                               # Generous on purpose: lz4 has been measured at ~10s
                               # from a healthy connection, so a tight probe would
                               # wrongly condemn a mirror that works fine.
PREFLIGHT_ENOUGH_MIRRORS = 2   # stop probing once this many answer -- no reason to
                               # sit through a dead mirror's timeout every run

REQUEST_TIMEOUT_S = 100        # per-chunk patience once we know the host answers
MAX_CONSECUTIVE_NET_FAILURES = 3   # this many in a row means the network is gone
FETCH_BUDGET_S = 25 * 60       # hard wall-clock cap on one full run

MILES_TO_M = 1609.344
DENSIFY_MI = 4.0            # max spacing between vertices before we insert extras, for chunking
MAX_CHUNK_SPAN_DEG = 0.12  # keep each Overpass query's bbox under ~8-10 miles/side
CHUNK_PAD_DEG = 0.025

PUSHPIN_YELLOW = "http://maps.google.com/mapfiles/kml/pushpin/ylw-pushpin.png"
PUSHPIN_RED = "http://maps.google.com/mapfiles/kml/pushpin/red-pushpin.png"

COLOR_MINE = simplekml.Color.rgb(0, 200, 0)
COLOR_CORRIDOR = simplekml.Color.rgb(120, 120, 120)
COLOR_POWER_NEAR = simplekml.Color.rgb(220, 30, 30)
COLOR_POWER_CROSS = simplekml.Color.rgb(255, 140, 0)
COLOR_PIPE_NEAR = simplekml.Color.rgb(160, 40, 200)
COLOR_PIPE_CROSS = simplekml.Color.rgb(255, 0, 220)
COLOR_SUBSTATION = simplekml.Color.rgb(255, 215, 0)

# Cache lives in a writable temp folder so a read-only deploy host can never
# crash the app on a cache write.
CACHE_DIR = os.path.join(tempfile.gettempdir(), "infra_cache")
CACHE_MAX_AGE_SECONDS = 7 * 24 * 60 * 60  # auto-refetch once a cached result is a week old


# --------------------------------------------------------------------------
# 1. read the source KMZ
# --------------------------------------------------------------------------

def read_kmz_geom(path):
    """Extract the first LineString or Polygon placemark's geometry from a KMZ (or KML).

    Returns (geom_wgs84, kind, name) where kind is "line" or "polygon".
    Whichever geometry tag appears first in the document wins if a file
    somehow has both (KMZ exports from Earth Pro normally have just one).
    """
    if path.lower().endswith(".kmz"):
        with zipfile.ZipFile(path) as z:
            kml_name = next(n for n in z.namelist() if n.lower().endswith(".kml"))
            text = z.read(kml_name).decode("utf-8")
    else:
        text = open(path, encoding="utf-8").read()

    poly_m = re.search(r"<Polygon\b.*?</Polygon>", text, re.S)
    line_m = re.search(r"<LineString\b.*?</LineString>", text, re.S)

    if poly_m and (not line_m or poly_m.start() < line_m.start()):
        outer_m = re.search(r"<outerBoundaryIs>.*?<coordinates>(.*?)</coordinates>", poly_m.group(0), re.S)
        if not outer_m:
            raise ValueError(f"No outer boundary <coordinates> found in Polygon in {path}")
        pts = [tuple(map(float, c.split(","))) for c in outer_m.group(1).split()]
        lonlat = [(p[0], p[1]) for p in pts]
        geom = Polygon(lonlat)
        kind = "polygon"
    elif line_m:
        coords_m = re.search(r"<coordinates>(.*?)</coordinates>", line_m.group(0), re.S)
        if not coords_m:
            raise ValueError(f"No <coordinates> found in LineString in {path}")
        pts = [tuple(map(float, c.split(","))) for c in coords_m.group(1).split()]
        lonlat = [(p[0], p[1]) for p in pts]
        geom = LineString(lonlat)
        kind = "line"
    else:
        raise ValueError(f"No LineString or Polygon placemark found in {path}")

    name_m = re.search(r"<Placemark[^>]*>.*?<name>(.*?)</name>", text, re.S)
    geom_name = name_m.group(1).strip() if name_m else os.path.splitext(os.path.basename(path))[0]
    return geom, kind, geom_name


# --------------------------------------------------------------------------
# 2. build the search corridor + Overpass query chunks
# --------------------------------------------------------------------------

def build_corridor(geom_wgs84, radius_miles):
    """Buffer a route (LineString) or area (Polygon) outward by radius_miles.

    Works the same for either geometry type -- shapely buffer/distance don't
    care whether the shape is a line or a polygon.
    """
    lon0, lat0 = geom_wgs84.centroid.x, geom_wgs84.centroid.y
    aeqd = f"+proj=aeqd +lat_0={lat0} +lon_0={lon0} +datum=WGS84 +units=m +no_defs"
    to_m = Transformer.from_crs("EPSG:4326", aeqd, always_xy=True)
    to_wgs = Transformer.from_crs(aeqd, "EPSG:4326", always_xy=True)

    def to_meters(geom):
        return shp_transform(lambda x, y, z=None: to_m.transform(x, y), geom)

    def to_wgs84(geom):
        return shp_transform(lambda x, y, z=None: to_wgs.transform(x, y), geom)

    geom_m = to_meters(geom_wgs84)
    corridor_m = geom_m.buffer(radius_miles * MILES_TO_M, resolution=8, cap_style=1, join_style=1)
    corridor_wgs84 = to_wgs84(corridor_m)
    return geom_wgs84, geom_m, corridor_wgs84, corridor_m, to_meters


def densify(lonlat, step_miles=DENSIFY_MI):
    geod = Geod(ellps="WGS84")
    out = [lonlat[0]]
    for (lon1, lat1), (lon2, lat2) in zip(lonlat, lonlat[1:]):
        _, _, seg_m = geod.inv(lon1, lat1, lon2, lat2)
        nsteps = max(1, math.ceil((seg_m / MILES_TO_M) / step_miles))
        for s in range(1, nsteps + 1):
            f = s / nsteps
            out.append((lon1 + (lon2 - lon1) * f, lat1 + (lat2 - lat1) * f))
    return out


def build_query_chunks(lonlat):
    dense = densify(lonlat)
    chunks = []
    n = len(dense)
    i = 0
    while i < n - 1:
        j = i + 1
        minlon, maxlon = dense[i][0], dense[i][0]
        minlat, maxlat = dense[i][1], dense[i][1]
        while j < n:
            lon, lat = dense[j]
            nminlon, nmaxlon = min(minlon, lon), max(maxlon, lon)
            nminlat, nmaxlat = min(minlat, lat), max(maxlat, lat)
            if (nmaxlon - nminlon) > MAX_CHUNK_SPAN_DEG or (nmaxlat - nminlat) > MAX_CHUNK_SPAN_DEG:
                break
            minlon, maxlon, minlat, maxlat = nminlon, nmaxlon, nminlat, nmaxlat
            j += 1
        if j == i + 1:
            lon, lat = dense[j]
            minlon, maxlon = min(minlon, lon), max(maxlon, lon)
            minlat, maxlat = min(minlat, lat), max(maxlat, lat)
            j += 1
        chunks.append((minlat - CHUNK_PAD_DEG, minlon - CHUNK_PAD_DEG, maxlat + CHUNK_PAD_DEG, maxlon + CHUNK_PAD_DEG))
        i = j - 1
    return chunks


def build_grid_chunks(corridor_wgs84):
    """Tile a polygon's (buffered) bounding box into bbox chunks under the
    Overpass span limit, keeping only cells that actually touch the corridor.

    Unlike build_query_chunks (which follows a line's vertices), a polygon's
    interior can be far from any boundary vertex, so this covers the whole
    area with a grid instead of tracing the perimeter.
    """
    minlon, minlat, maxlon, maxlat = corridor_wgs84.bounds
    nlon = max(1, math.ceil((maxlon - minlon) / MAX_CHUNK_SPAN_DEG))
    nlat = max(1, math.ceil((maxlat - minlat) / MAX_CHUNK_SPAN_DEG))
    lon_step = (maxlon - minlon) / nlon
    lat_step = (maxlat - minlat) / nlat
    chunks = []
    for i in range(nlon):
        for j in range(nlat):
            c_minlon = minlon + i * lon_step
            c_maxlon = minlon + (i + 1) * lon_step
            c_minlat = minlat + j * lat_step
            c_maxlat = minlat + (j + 1) * lat_step
            if box(c_minlon, c_minlat, c_maxlon, c_maxlat).intersects(corridor_wgs84):
                chunks.append((c_minlat - CHUNK_PAD_DEG, c_minlon - CHUNK_PAD_DEG,
                               c_maxlat + CHUNK_PAD_DEG, c_maxlon + CHUNK_PAD_DEG))
    return chunks


# --------------------------------------------------------------------------
# 3. fetch from Overpass (with retry/mirror fallback + auto bbox-splitting)
# --------------------------------------------------------------------------

def overpass_query_text(bbox, include):
    s, w, n, e = bbox
    bb = f"{s},{w},{n},{e}"
    clauses = []
    if "power" in include:
        clauses.append(f'way["power"~"^(line|minor_line|cable)$"]({bb});')
    if "substation" in include:
        clauses.append(f'node["power"="substation"]({bb});')
        clauses.append(f'way["power"="substation"]({bb});')
    if "pipeline" in include:
        clauses.append(f'way["man_made"="pipeline"]({bb});')
        clauses.append(f'relation["man_made"="pipeline"]({bb});')
    return '[out:json][timeout:90];\n(\n  ' + "\n  ".join(clauses) + "\n);\nout geom;"


class OverpassUnreachable(RuntimeError):
    """The network can't get to Overpass at all.

    Distinct from Overpass being reachable but unhappy with one query -- that is
    recoverable, this isn't, and the whole point is to stop fast instead of
    grinding through every remaining chunk into a connection that is already gone.

    Carries whatever was fetched before the abort so the caller can still build a
    partial KMZ instead of throwing the work away.
    """

    def __init__(self, message, elements=None, done=0, total=0):
        super().__init__(message)
        self.elements = elements or []
        self.done = done
        self.total = total


def preflight_overpass(timeout=PREFLIGHT_TIMEOUT_S):
    """Probe every mirror with a trivial query before committing to a full run.

    This asks exactly one question: can this network get packets to Overpass and
    back? It deliberately does NOT care whether the server liked the query. A 504
    or 429 means the server answered -- the network path is fine and the mirror is
    kept, because fetch_bbox's retry/split logic is built for exactly that case.
    Only a connection-level failure, or a 200 that isn't JSON (a proxy standing in
    for the real response), means this network genuinely cannot get through.

    Returns (usable_mirrors, notes). Costs a few seconds and turns "ran for 40
    minutes and produced nothing" into an answer you get before you walk away.
    """
    probe = "[out:json][timeout:10];node(0.0,0.0,0.001,0.001);out count;"
    usable, notes = [], []
    for mirror in OVERPASS_MIRRORS:
        host = mirror.split("/")[2]
        t0 = time.monotonic()
        try:
            r = requests.post(mirror, data=probe, headers=HEADERS, timeout=timeout)
        except requests.RequestException as e:
            notes.append(f"{host}: unreachable ({type(e).__name__})")
            continue
        dt = time.monotonic() - t0

        if r.status_code == 200:
            try:
                r.json()
            except ValueError:
                notes.append(f"{host}: HTTP 200 but the body isn't JSON -- something on "
                             f"this network is intercepting the request")
                continue
            notes.append(f"{host}: OK ({dt:.1f}s)")
        else:
            # Reachable, just loaded. Keep it -- this is what the retries are for.
            notes.append(f"{host}: reachable but busy (HTTP {r.status_code} after "
                         f"{dt:.1f}s) -- usable, may be slow")

        usable.append(mirror)
        if len(usable) >= PREFLIGHT_ENOUGH_MIRRORS:
            break
    return usable, notes


def fetch_bbox(bbox, include, mirrors, state, depth=0, max_depth=2):
    """Fetch one bbox, telling two very different failures apart.

    Network-level (DNS/connect/read timeout): the host is unreachable from here.
    Splitting the bbox cannot help -- a smaller query still has nowhere to go --
    so we never split on these, and enough of them in a row aborts the run.

    Server-level (429/504/5xx): Overpass answered, it just didn't like the query,
    usually because the bbox is too big or the mirror is loaded. Splitting is the
    right cure there, so that path keeps its original patience and depth.
    """
    q = overpass_query_text(bbox, include)
    server_said_no = False

    for attempt in range(3):
        mirror = mirrors[attempt % len(mirrors)]
        try:
            r = requests.post(mirror, data=q, headers=HEADERS, timeout=REQUEST_TIMEOUT_S)
        except requests.RequestException as e:
            state["net_failures"] += 1
            if state["net_failures"] >= MAX_CONSECUTIVE_NET_FAILURES:
                raise OverpassUnreachable(
                    f"Lost contact with Overpass after {state['net_failures']} consecutive "
                    f"network failures (last: {type(e).__name__} talking to "
                    f"{mirror.split('/')[2]})."
                ) from e
            time.sleep(4 * (attempt + 1))
            continue

        state["net_failures"] = 0
        if r.status_code == 200:
            try:
                return r.json().get("elements", [])
            except ValueError as e:
                raise OverpassUnreachable(
                    f"{mirror.split('/')[2]} returned HTTP 200 that isn't JSON "
                    f"(content-type {r.headers.get('Content-Type', 'unknown')}). A proxy or "
                    f"captive portal is standing in for the real response."
                ) from e
        server_said_no = True
        time.sleep(4 * (attempt + 1))

    if server_said_no and depth < max_depth:
        s, w, n, e = bbox
        midlat, midlon = (s + n) / 2, (w + e) / 2
        subs = [(s, w, midlat, midlon), (s, midlon, midlat, e),
                (midlat, w, n, midlon), (midlat, midlon, n, e)]
        out = []
        for sub in subs:
            out.extend(fetch_bbox(sub, include, mirrors, state, depth + 1, max_depth))
            time.sleep(1.5)
        return out

    if depth == 0:
        state["failed_chunks"].append(bbox)
    return []


def fetch_all(chunks, include, progress_cb=None, mirrors=None, budget_s=FETCH_BUDGET_S,
              cache_dir=None):
    """Fetch every chunk. Returns (elements, failed_chunks, n_from_cache).

    Chunks already sitting in the per-chunk cache are served from disk and cost no
    network call and no rate-limit sleep, so re-running a route that died partway
    through only fetches the chunks actually missing -- usually seconds, not another
    full run.

    progress_cb(idx, total, elements_in_chunk, unique_so_far, from_cache), if given,
    is called after each chunk instead of (in addition to) the default print.

    Raises OverpassUnreachable -- carrying everything fetched so far -- if the
    network drops out mid-run or the run blows through budget_s. A clear message
    plus a partial result at 25 minutes beats a blank screen at 40.
    """
    mirrors = mirrors or OVERPASS_MIRRORS
    state = {"net_failures": 0, "failed_chunks": []}
    deadline = time.monotonic() + budget_s
    unique = {}
    n_cached = 0

    def collect(els):
        for el in els:
            unique[(el["type"], el["id"])] = el

    for idx, bbox in enumerate(chunks):
        cached = load_chunk(cache_dir, bbox, include) if cache_dir else None
        if cached is not None:
            collect(cached)
            n_cached += 1
            if progress_cb:
                progress_cb(idx + 1, len(chunks), len(cached), len(unique), True)
            continue  # no network, no sleep -- this is what makes a resume fast

        # Budget is only spent on chunks we actually fetch, so resuming a mostly
        # cached route can never trip it.
        if time.monotonic() > deadline:
            raise OverpassUnreachable(
                f"Ran out of time after {budget_s / 60:.0f} minutes with {idx} of "
                f"{len(chunks)} chunks done. Overpass is answering too slowly from this "
                f"network to finish this route.",
                elements=list(unique.values()), done=idx, total=len(chunks),
            )

        failed_before = len(state["failed_chunks"])
        try:
            els = fetch_bbox(bbox, include, mirrors, state)
        except OverpassUnreachable as e:
            raise OverpassUnreachable(
                str(e), elements=list(unique.values()), done=idx, total=len(chunks)
            ) from e

        collect(els)
        # Never cache a chunk that failed -- that would bake the gap in for a week.
        if cache_dir and len(state["failed_chunks"]) == failed_before:
            save_chunk(cache_dir, bbox, include, els)

        if progress_cb:
            progress_cb(idx + 1, len(chunks), len(els), len(unique), False)
        else:
            print(f"  chunk {idx + 1}/{len(chunks)}: {len(els)} elements ({len(unique)} unique so far)")
        time.sleep(1.2)
    return list(unique.values()), state["failed_chunks"], n_cached


# --------------------------------------------------------------------------
# cache
# --------------------------------------------------------------------------

def cache_path_for_key(cache_dir, key):
    """Cache filename is content-derived (hash of route+radius+include), not the
    input filename -- so two different files that happen to share a name never
    collide, and re-uploading the same route/settings always hits the cache."""
    os.makedirs(cache_dir, exist_ok=True)
    return os.path.join(cache_dir, f"{key[:24]}.json")


def cache_key(lonlat, radius_miles, include, kind):
    payload = json.dumps({
        "kind": kind,
        "lonlat": [[round(x, 6), round(y, 6)] for x, y in lonlat],
        "radius_miles": radius_miles,
        "include": sorted(include),
    }, sort_keys=True)
    return hashlib.sha256(payload.encode()).hexdigest()


def load_cache(path, key):
    """Returns None (forcing a fresh fetch) if there's no cache, it's for a
    different key, or it's older than CACHE_MAX_AGE_SECONDS -- so results
    never go stale for longer than that even though there's no manual
    refresh control in the UI."""
    if not os.path.exists(path):
        return None
    try:
        data = json.load(open(path, encoding="utf-8"))
    except (json.JSONDecodeError, OSError):
        return None
    if data.get("key") != key:
        return None
    if time.time() - data.get("fetched_at", 0) > CACHE_MAX_AGE_SECONDS:
        return None
    return data.get("elements")


def save_cache(path, key, elements):
    try:
        json.dump(
            {"key": key, "elements": elements, "fetched_at": time.time()},
            open(path, "w", encoding="utf-8"),
        )
    except OSError:
        pass  # caching is a nice-to-have; never let a write failure crash a run


# Per-chunk cache. The whole-route cache above is all-or-nothing and only written
# on full success, so a run that dies at chunk 55 of 60 leaves nothing behind and
# the retry starts from zero. Caching each chunk the moment it lands makes a run
# resumable: re-running skips everything already fetched and pulls only the gaps.
# Keyed purely on bbox+include, so overlapping routes share chunks too.

def chunk_cache_key(bbox, include):
    payload = json.dumps({
        "bbox": [round(v, 6) for v in bbox],
        "include": sorted(include),
    }, sort_keys=True)
    return hashlib.sha256(payload.encode()).hexdigest()


def chunk_cache_path(cache_dir, key):
    d = os.path.join(cache_dir, "chunks")
    os.makedirs(d, exist_ok=True)
    return os.path.join(d, f"{key[:24]}.json")


def load_chunk(cache_dir, bbox, include):
    """Returns the cached element list for this bbox, or None to fetch it."""
    key = chunk_cache_key(bbox, include)
    return load_cache(chunk_cache_path(cache_dir, key), key)


def save_chunk(cache_dir, bbox, include, elements):
    key = chunk_cache_key(bbox, include)
    save_cache(chunk_cache_path(cache_dir, key), key, elements)


# --------------------------------------------------------------------------
# 4. classify + clip to the true buffer
# --------------------------------------------------------------------------

def elem_geometry_wgs84(el):
    if el["type"] == "node":
        return Point(el["lon"], el["lat"])
    geom = el.get("geometry")
    if not geom:
        return None
    coords = [(pt["lon"], pt["lat"]) for pt in geom if pt is not None]
    if len(coords) < 2:
        return Point(coords[0]) if coords else None
    return LineString(coords)


def classify_tags(tags):
    power = tags.get("power")
    if power in ("line", "minor_line", "cable"):
        return "power_line"
    if power == "substation":
        return "substation"
    if tags.get("man_made") == "pipeline":
        return "pipeline"
    return None


def process_elements(elements, corridor_m, route_m, to_meters, crossing_tol_m):
    results = {"power_line": [], "pipeline": [], "substation": []}
    for el in elements:
        cat = classify_tags(el.get("tags", {}))
        if not cat:
            continue
        geom_wgs84 = elem_geometry_wgs84(el)
        if geom_wgs84 is None or geom_wgs84.is_empty:
            continue
        geom_m = to_meters(geom_wgs84)
        if not geom_m.intersects(corridor_m):
            continue
        dist_m = geom_m.distance(route_m)
        results[cat].append({
            "id": el["id"], "type": el["type"], "tags": el.get("tags", {}),
            "geom_wgs84": geom_wgs84, "dist_ft": dist_m * 3.28084,
            "is_crossing": dist_m <= crossing_tol_m,
        })
    for cat in results:
        results[cat].sort(key=lambda r: r["dist_ft"])
    return results


# --------------------------------------------------------------------------
# 5. render KMZ
# --------------------------------------------------------------------------

def format_kv_name(voltage_str):
    if not voltage_str or voltage_str == "unknown":
        return "Power line (voltage unknown)"
    vals = []
    for part in voltage_str.split(";"):
        part = part.strip()
        try:
            v_kv = float(part) / 1000
        except ValueError:
            continue
        if v_kv not in vals:
            vals.append(v_kv)
    if not vals:
        return "Power line (voltage unknown)"
    fmt = lambda v: str(int(v)) if v == int(v) else str(round(v, 1))
    return "/".join(fmt(v) for v in vals) + " kV Power line"


def osm_url(el_type, el_id):
    return f"https://www.openstreetmap.org/{el_type}/{el_id}"


def describe(rec, extra_rows, route_label, kind="line"):
    inside_label = "CROSSES route" if kind == "line" else "Inside area"
    rows = [
        (f"Distance to {route_label}", f"{rec['dist_ft']:.0f} ft ({rec['dist_ft'] / 5280:.2f} mi)"),
        ("Status", inside_label if rec["is_crossing"] else "Nearby"),
    ] + extra_rows + [
        ("OSM " + rec["type"] + " id", rec["id"]),
        ("View on OpenStreetMap", f'<a href="{osm_url(rec["type"], rec["id"])}">{osm_url(rec["type"], rec["id"])}</a>'),
        ("View on OpenInfraMap", '<a href="https://openinframap.org/#17/{:.4f}/{:.4f}">openinframap.org</a>'.format(
            rec["geom_wgs84"].centroid.y, rec["geom_wgs84"].centroid.x)),
    ]
    body = "".join(
        f"<tr><td><b>{html.escape(str(k))}</b></td><td>{v if k.startswith('View') else html.escape(str(v))}</td></tr>"
        for k, v in rows
    )
    return f'<table border="0">{body}</table>'


def render_kmz(route_name, geom_wgs84, kind, corridor_wgs84, results, include, output_path, crossing_tol_ft):
    kml = simplekml.Kml(name=os.path.splitext(os.path.basename(output_path))[0])
    inside_folder_label = "Crossing" if kind == "line" else "Inside"

    def line_style(ls, color, width):
        ls.style.linestyle.color = color
        ls.style.linestyle.width = width

    if kind == "line":
        fol_mine = kml.newfolder(name=f"{route_name} (Proposed)")
        ls = fol_mine.newlinestring(name=route_name, coords=list(geom_wgs84.coords))
        line_style(ls, COLOR_MINE, 5)
    else:
        fol_mine = kml.newfolder(name=f"{route_name} (Area of Interest)")
        poly = fol_mine.newpolygon(name=route_name)
        poly.outerboundaryis = list(geom_wgs84.exterior.coords)
        poly.style.linestyle.color = COLOR_MINE
        poly.style.linestyle.width = 3
        poly.style.polystyle.fill = 0
        poly.style.polystyle.outline = 1

    corridor_label = "Search Corridor (reference)" if kind == "line" else "Search Buffer (reference)"
    fol_corr = kml.newfolder(name=corridor_label)
    p = fol_corr.newpolygon(name=corridor_label)
    p.outerboundaryis = list(corridor_wgs84.exterior.coords)
    p.innerboundaryis = [list(r.coords) for r in corridor_wgs84.interiors]
    p.style.linestyle.color = COLOR_CORRIDOR
    p.style.linestyle.width = 1.5
    p.style.polystyle.fill = 0
    p.style.polystyle.outline = 1

    if "power" in include and results["power_line"]:
        pls = results["power_line"]
        fol = kml.newfolder(name=f"Existing Power Lines ({len(pls)})")
        fol_cross = fol.newfolder(name=inside_folder_label)
        fol_near = fol.newfolder(name="Nearby")
        for rec in pls:
            tags = rec["tags"]
            geom = rec["geom_wgs84"]
            if not isinstance(geom, LineString):
                continue
            voltage = tags.get("voltage", "unknown")
            name = tags.get("name") or format_kv_name(voltage)
            parent = fol_cross if rec["is_crossing"] else fol_near
            ls = parent.newlinestring(name=name, coords=list(geom.coords))
            color = COLOR_POWER_CROSS if rec["is_crossing"] else COLOR_POWER_NEAR
            line_style(ls, color, 4 if rec["is_crossing"] else 2.5)
            ls.description = describe(rec, [
                ("Power line type", tags.get("power")),
                ("Voltage", f"{voltage} V" if voltage != "unknown" else "unknown"),
                ("Operator/Owner", tags.get("operator", tags.get("owner", "unknown"))),
                ("Circuits", tags.get("circuits", "unknown")),
                ("Cables", tags.get("cables", "unknown")),
            ], route_name, kind)

    if "pipeline" in include and results["pipeline"]:
        pls = results["pipeline"]
        fol = kml.newfolder(name=f"Existing Pipelines - Other ({len(pls)})")
        fol_cross = fol.newfolder(name=inside_folder_label)
        fol_near = fol.newfolder(name="Nearby")
        for rec in pls:
            tags = rec["tags"]
            geom = rec["geom_wgs84"]
            if not isinstance(geom, LineString):
                continue
            substance = tags.get("substance", tags.get("content", "unknown"))
            name = tags.get("name") or f"Pipeline ({substance})"
            parent = fol_cross if rec["is_crossing"] else fol_near
            ls = parent.newlinestring(name=name, coords=list(geom.coords))
            color = COLOR_PIPE_CROSS if rec["is_crossing"] else COLOR_PIPE_NEAR
            line_style(ls, color, 4 if rec["is_crossing"] else 2.5)
            ls.description = describe(rec, [
                ("Substance", substance),
                ("Operator/Owner", tags.get("operator", tags.get("owner", "unknown"))),
                ("Diameter", tags.get("diameter", "unknown")),
                ("Location", tags.get("location", "unknown")),
            ], route_name, kind)

    if "substation" in include and results["substation"]:
        subs = results["substation"]
        fol = kml.newfolder(name=f"Substations ({len(subs)})")
        for rec in subs:
            tags = rec["tags"]
            geom = rec["geom_wgs84"]
            name = tags.get("name") or "Substation"
            center = geom if isinstance(geom, Point) else geom.centroid
            pt = fol.newpoint(name=name, coords=[(center.x, center.y)])
            pt.style.iconstyle.icon.href = PUSHPIN_RED if rec["is_crossing"] else PUSHPIN_YELLOW
            pt.style.iconstyle.scale = 1.1
            pt.description = describe(rec, [
                ("Operator/Owner", tags.get("operator", tags.get("owner", "unknown"))),
                ("Voltage", tags.get("voltage", "unknown")),
            ], route_name, kind)

    os.makedirs(os.path.dirname(os.path.abspath(output_path)), exist_ok=True)
    kml.savekmz(output_path)


# --------------------------------------------------------------------------
# 6. interactive in-browser map
# --------------------------------------------------------------------------

CATEGORY_COLOR = {"power_line": "#4caf50", "pipeline": "#f97316"}
SUBSTATION_COLOR = "#7c3aed"
ROUTE_COLOR = "#dc2626"
CORRIDOR_COLOR = "#374151"


def voltage_label(voltage_str):
    """Compact 'X kV' / 'X/Y kV' label for the on-map voltage tag, or None
    if OSM has no usable voltage value for this line (coverage isn't 100%)."""
    if not voltage_str or voltage_str == "unknown":
        return None
    vals = []
    for part in voltage_str.split(";"):
        part = part.strip()
        try:
            v_kv = float(part) / 1000
        except ValueError:
            continue
        if v_kv not in vals:
            vals.append(v_kv)
    if not vals:
        return None
    fmt = lambda v: str(int(v)) if v == int(v) else str(round(v, 1))
    return "/".join(fmt(v) for v in vals) + " kV"
BASEMAP_BG = "#f2efe9"


def make_base_map(location, zoom_start):
    """A folium.Map on standard OpenStreetMap tiles, wired to actually fill
    the browser viewport and recover from flaky tile loads:

    1. The outer <iframe> streamlit-folium renders into gets pinned to
       position:fixed/100vw/100vh from the CSS injected in the main app --
       but Leaflet measures its container's pixel size once at construction
       time and never re-measures on its own, so without an explicit
       map.invalidateSize() call the map stays the size it was *before* the
       CSS resize and blank space appears below/beside it. window.frameElement
       (valid same-origin) lets the map's own script find its iframe, resize
       it directly, and call invalidateSize() -- including on every window
       'resize' event, which the iframe's own window *does* receive when its
       CSS box changes.
    2. The tile CDN occasionally hangs/503s under bursty load, leaving
       permanent gray squares (Leaflet doesn't retry failed tiles on its
       own). A tileerror handler retries each failed tile after a beat, and
       a periodic sweep force-reloads anything still unloaded after 4s.
    """
    m = folium.Map(location=location, zoom_start=zoom_start, tiles=None)
    # detect_retina=False: skip the heavier @2x tile variant. On a slow/flaky
    # path to the tile CDN, smaller payloads finish more often before timing out.
    tile_layer = folium.TileLayer(
        tiles="OpenStreetMap", name="base", detect_retina=False,
    ).add_to(m)
    map_var = m.get_name()
    tile_var = tile_layer.get_name()

    # The default zoom control (top-left) sits right where the floating
    # "Upload" bubble lives in the main app UI, and the bottom corners are
    # ruled out too -- the results bar spans nearly the full width. Top-center
    # is the one gap none of the floating bubbles/bars ever reach into.
    reposition_style = folium.Element("""
<style>
.leaflet-top.leaflet-left {
    left: 50% !important;
    transform: translateX(-50%);
}
.leaflet-tooltip:before { display: none; }
/* streamlit-folium's own template hardcodes these wrapper elements'
   height to whatever fixed pixel value was passed as st_folium(height=...)
   (baked in as e.g. style="height: 800px" regardless of the outer iframe's
   actual size), so the map itself stops partway down any screen taller
   than that value no matter how correctly the outer iframe gets resized.
   Overriding them to fill their container removes that ceiling. */
html, body, #root, #parent, .float-container, .float-child, #map_div {
    height: 100% !important;
}
/* Drop Leaflet's own "Leaflet | " self-credit (flag icon + link) from the
   attribution control, keeping the tile provider's required OpenStreetMap
   credit. Any script embedded via folium's .html.add_child() -- like the
   pinFrame hack below -- is inserted through React's dangerouslySetInnerHTML
   and never actually executes (a standard browser behavior: script tags
   inserted via innerHTML are inert), so this has to be done in plain CSS
   rather than by mutating the DOM at runtime. */
.leaflet-control-attribution a[href="https://leafletjs.com"],
.leaflet-control-attribution span[aria-hidden="true"] {
    display: none;
}
</style>
""")
    m.get_root().header.add_child(reposition_style)

    fix_script = folium.Element(f"""
<script>
(function() {{
    function pinFrame() {{
        try {{
            var f = window.frameElement;
            if (f) {{
                // The streamlit-folium component itself calls
                // Streamlit.setFrameHeight() -- pinned back to whatever fixed
                // pixel height was passed into st_folium() -- every time the
                // map's data changes (view/zoom/click), directly overwriting
                // the inline style below and fighting this fix. A
                // MutationObserver reacts to that overwrite the instant it
                // happens instead of waiting out the polling interval further
                // down, so the pixel height it briefly resets to is never
                // visible. Disconnected while WE write to the style attribute
                // below, otherwise our own writes would re-trigger it forever.
                if (f._pinObserver) {{ f._pinObserver.disconnect(); }}

                // A fixed-position element is only fixed to the true viewport
                // if NO ancestor has a transform/filter/will-change -- any of
                // those creates a new containing block, and 'fixed' collapses
                // to that ancestor's box instead (this is exactly what makes
                // the map appear stuck in one small corner). Re-parenting the
                // iframe directly under <body> sidesteps the whole problem.
                var body = window.parent.document.body;
                if (body && f.parentElement !== body) {{
                    body.appendChild(f);
                }}
                f.style.setProperty('position', 'fixed', 'important');
                f.style.setProperty('inset', '0', 'important');
                f.style.setProperty('width', '100vw', 'important');
                f.style.setProperty('height', '100vh', 'important');
                f.style.setProperty('z-index', '0', 'important');
                f.style.setProperty('border', 'none', 'important');

                if (!f._pinObserver) {{
                    f._pinObserver = new MutationObserver(pinFrame);
                }}
                f._pinObserver.observe(f, {{ attributes: true, attributeFilter: ['style'] }});
            }}
            if (window.parent && window.parent.document && window.parent.document.body) {{
                window.parent.document.body.style.setProperty('background', '{BASEMAP_BG}', 'important');
            }}
        }} catch (e) {{}}
        if (window.{map_var}) {{ window.{map_var}.invalidateSize(); }}
    }}
    pinFrame();
    window.addEventListener('resize', pinFrame);
    setInterval(pinFrame, 300);

    // Fast path: an outright load failure (404/503/network error) retries almost
    // immediately.
    function attachErrorRetry() {{
        if (window.{tile_var}) {{
            window.{tile_var}.on('tileerror', function(e) {{
                setTimeout(function() {{
                    var img = e.tile;
                    var base = img.src.split('?')[0];
                    img.src = base + '?retry=' + Date.now();
                }}, 800);
            }});
        }} else {{
            setTimeout(attachErrorRetry, 200);
        }}
    }}
    attachErrorRetry();

    // Slow path: a request that neither loads nor errors (just hangs on a
    // congested connection) never fires 'tileerror', so periodically force a
    // fresh request for anything that's been sitting unloaded too long.
    function sweepStuckTiles() {{
        try {{
            var tiles = document.querySelectorAll('.leaflet-tile-pane img.leaflet-tile:not(.leaflet-tile-loaded)');
            var now = Date.now();
            tiles.forEach(function(img) {{
                if (!img.dataset.bornAt) {{
                    img.dataset.bornAt = now;
                    return;
                }}
                var lastTry = img.dataset.retryStamp ? parseInt(img.dataset.retryStamp) : parseInt(img.dataset.bornAt);
                if (now - lastTry > 4000) {{
                    var base = img.src.split('?')[0];
                    img.src = base + '?retry=' + now;
                    img.dataset.retryStamp = now;
                }}
            }});
        }} catch (e) {{}}
    }}
    setInterval(sweepStuckTiles, 2000);
}})();
</script>
""")
    m.get_root().html.add_child(fix_script)
    return m


def build_folium_map(route_name, geom_wgs84, kind, corridor_wgs84, results, include):
    """Minimalist map: standard OpenStreetMap tiles, one flat color per
    feature category, plain circle markers for substations. Tooltips only --
    no popups/FeatureGroup/LayerControl, since that combo made st_folium
    rerun the whole app on every hover/click and blank the page.
    """
    center = geom_wgs84.centroid
    m = make_base_map([center.y, center.x], zoom_start=11)

    folium.Polygon(
        [(lat, lon) for lon, lat in corridor_wgs84.exterior.coords],
        color=CORRIDOR_COLOR, weight=1, dash_array="4, 6", fill=False, opacity=0.4,
        tooltip="Search buffer",
    ).add_to(m)

    include_key = {"power_line": "power", "pipeline": "pipeline"}
    for cat, color in CATEGORY_COLOR.items():
        if include_key[cat] not in include:
            continue
        for rec in results[cat]:
            geom = rec["geom_wgs84"]
            if geom.geom_type != "LineString":
                continue
            label = rec["tags"].get("name") or ("Power line" if cat == "power_line" else "Pipeline")
            status = "crossing" if rec["is_crossing"] else "nearby"

            # Power lines show name + voltage together on hover/click, when
            # OSM has a usable voltage tag.
            vlabel = voltage_label(rec["tags"].get("voltage")) if cat == "power_line" else None
            if vlabel:
                tooltip = folium.Tooltip(
                    f"{label} · {vlabel} ({status})", permanent=False, sticky=True,
                    style=(
                        f"background: rgba(255,255,255,0.92); border: 1px solid {color}; "
                        f"color: {color}; font-size: 11px; font-weight: 600; "
                        "padding: 1px 6px; border-radius: 999px; box-shadow: none;"
                    ),
                )
            else:
                tooltip = f"{label} ({status})"

            folium.PolyLine(
                [(lat, lon) for lon, lat in geom.coords],
                color=color, weight=3, opacity=0.9,
                tooltip=tooltip,
            ).add_to(m)

    if "substation" in include:
        for rec in results["substation"]:
            geom = rec["geom_wgs84"]
            pt = geom if geom.geom_type == "Point" else geom.centroid
            name = rec["tags"].get("name", "Substation")
            status = "crossing" if rec["is_crossing"] else "nearby"
            folium.CircleMarker(
                [pt.y, pt.x], radius=6, color=SUBSTATION_COLOR, weight=1,
                fill=True, fill_color=SUBSTATION_COLOR, fill_opacity=0.9,
                tooltip=f"{name} ({status})",
            ).add_to(m)

    # Drawn last (and so painted on top of every other layer -- Leaflet
    # stacks same-pane layers in add order) so the input route is never
    # buried under a dense tangle of existing pipelines/power lines.
    if kind == "line":
        folium.PolyLine(
            [(lat, lon) for lon, lat in geom_wgs84.coords],
            color=ROUTE_COLOR, weight=3, opacity=0.95, tooltip=route_name,
        ).add_to(m)
    else:
        folium.Polygon(
            [(lat, lon) for lon, lat in geom_wgs84.exterior.coords],
            color=ROUTE_COLOR, weight=2, fill=False, opacity=0.95, tooltip=route_name,
        ).add_to(m)

    minlon, minlat, maxlon, maxlat = corridor_wgs84.bounds
    m.fit_bounds([[minlat, minlon], [maxlat, maxlon]])
    return m


# --------------------------------------------------------------------------
# Streamlit UI
# --------------------------------------------------------------------------

st.set_page_config(page_title="Pipeline Scanner", page_icon="🗺️", layout="centered")

# One-time "how to use this" popup. Marking seen_intro True before the dialog
# is even opened (rather than only when the user clicks the button below)
# means it can't reappear on a later rerun no matter how it gets dismissed --
# including the native X in the dialog's corner, which runs none of our code.
if "seen_intro" not in st.session_state:
    st.session_state.seen_intro = False

@st.dialog("How to use Pipeline Scanner")
def show_intro():
    st.markdown(
        "1. **Upload** a KMZ/KML pipeline route (a line) or area of interest "
        "(a polygon) -- the kind Google Earth Pro exports.\n"
        "2. Set the **search radius** -- how far around the route/area to look.\n"
        "3. Choose which **feature types** to include: power lines, other "
        "pipelines, substations.\n"
        "4. Click **Generate KMZ** and watch the map fill in.\n"
        "5. **Download the KMZ** to get an annotated file showing everything "
        "nearby or crossing, ready to open in Google Earth."
    )
    if st.button("Got it"):
        st.rerun()

if not st.session_state.seen_intro:
    st.session_state.seen_intro = True
    show_intro()

st.markdown("""
<style>
@import url('https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700;800&display=swap');

html, body, [class*="css"] { font-family: 'Inter', sans-serif !important; }
html, body { background: #f2efe9 !important; }

[data-testid="stAppViewContainer"], .main, .block-container {
    background: transparent !important;
    padding: 0 !important;
    max-width: 100% !important;
}

[data-testid="stHeader"] {
    background: transparent !important;
    position: relative;
    z-index: 2;
}

iframe[title="streamlit_folium.st_folium"] {
    position: fixed !important;
    inset: 0 !important;
    width: 100vw !important;
    height: 100vh !important;
    z-index: 0 !important;
    border: none !important;
}

.st-key-corner_label {
    position: fixed;
    top: 1.1rem;
    left: 1.35rem;
    z-index: 2;
    color: #111111;
    font-weight: 800;
    font-size: 1.15rem;
    letter-spacing: 3px;
    text-transform: uppercase;
    pointer-events: none;
}

/* Same font-family/weight/color as the built-in "Deploy" label in
   Streamlit's own top-right toolbar. Bottom-left corner, on the same
   bottom line as the map's own "(c) OpenStreetMap contributors" credit in
   the opposite (bottom-right) corner. The profile link renders as an <a>,
   which would otherwise inherit the browser's default blue/underlined link
   styling instead of matching the rest of the signature. */
.st-key-corner_signature, .st-key-corner_signature p {
    position: fixed;
    bottom: 0;
    left: 0.75rem;
    z-index: 3;
    margin: 0;
    line-height: 22.4px;
    color: rgb(250, 250, 250);
    font-family: 'Inter', sans-serif;
    font-weight: 400;
    font-size: 8pt;
    white-space: nowrap;
    pointer-events: none;
}
.st-key-corner_signature a {
    color: inherit;
    font: inherit;
    text-decoration: none;
    pointer-events: auto;
}

/* Intro dialog: same glass-bubble look (background/blur/border) and text
   styling as the upload/options/legend bubbles, just squared off to 4px
   instead of their 16px radius. Emotion's own class names are auto-generated
   and unstable across versions, so this targets the dialog's direct child
   (the actual visible box) via the stable data-testid instead. */
[data-testid="stDialog"] > div {
    background: rgba(242, 239, 233, 0.65) !important;
    backdrop-filter: blur(12px);
    border: 1px solid rgba(0, 0, 0, 0.08);
    border-radius: 4px !important;
    box-shadow: none !important;
}
[data-testid="stDialog"] p,
[data-testid="stDialog"] li {
    color: #111111 !important;
    font-family: 'Inter', sans-serif !important;
}
/* Exact same styling as the bubble headers ("UPLOAD", "SCAN OPTIONS", etc.) --
   see .bubble-header. The dialog's title renders as h2 > span > p, not h1. */
[data-testid="stDialog"] h2,
[data-testid="stDialog"] h2 p {
    color: #111111 !important;
    font-family: 'Inter', sans-serif !important;
    font-size: 0.72rem !important;
    letter-spacing: 3px;
    text-transform: uppercase;
    font-weight: 600 !important;
}
/* "Got it" gets the same red-pill treatment as Generate KMZ/Download KMZ
   (see that rule further down), but with black text like Download KMZ --
   needs to win over the broader dark-text rule above regardless of DOM
   depth, hence the extra specificity here rather than relying on source
   order. */
[data-testid="stDialog"] button p {
    color: #111111 !important;
}

.st-key-upload_bubble, .st-key-options_bubble {
    position: fixed;
    top: 5rem;
    z-index: 2;
    background: rgba(242, 239, 233, 0.65);
    backdrop-filter: blur(12px);
    border: 1px solid rgba(0, 0, 0, 0.08);
    border-radius: 16px;
    padding: 1rem 1.1rem;
    max-height: calc(100vh - 8.4rem);
    overflow-y: auto;
}
.st-key-upload_bubble { left: 1.25rem; width: 300px; }
.st-key-options_bubble { right: 1.25rem; width: 260px; }

.st-key-legend_bubble {
    position: fixed;
    top: 21.5rem;
    left: 1.25rem;
    z-index: 2;
    width: fit-content;
    background: rgba(242, 239, 233, 0.65);
    backdrop-filter: blur(12px);
    border: 1px solid rgba(0, 0, 0, 0.08);
    border-radius: 16px;
    padding: 0.9rem 1.4rem 1.3rem 1.1rem;
}
.st-key-legend_bubble .legend-row {
    display: flex;
    align-items: center;
    gap: 0.6rem;
    margin: 0.4rem 0;
    font-size: 0.82rem;
    color: #111111;
    white-space: nowrap;
}
.st-key-legend_bubble .legend-swatch {
    display: inline-block;
    flex-shrink: 0;
}

.st-key-upload_bubble, .st-key-upload_bubble p, .st-key-upload_bubble label, .st-key-upload_bubble span,
.st-key-options_bubble, .st-key-options_bubble p, .st-key-options_bubble label, .st-key-options_bubble span {
    color: #111111 !important;
}

.bubble-header {
    font-family: 'Inter', sans-serif;
    font-size: 0.72rem;
    letter-spacing: 3px;
    text-transform: uppercase;
    color: #111111;
    font-weight: 600;
    margin: 0 0 0.6rem 0;
}

/* The "Generate KMZ" button keeps its own red/white styling -- untouched.
   Everything else that can be typed/dropped/stepped into (the file dropzone,
   its browse button, number inputs and their +/- steppers) switches from
   Streamlit's default dark widget chrome to the same cream tone as the
   bubble itself, so there are no leftover black boxes. */
.st-key-upload_bubble [data-testid="stFileUploaderDropzone"],
.st-key-upload_bubble [data-testid="stFileUploaderDropzone"] *,
.st-key-upload_bubble [data-testid="stFileUploaderDropzone"] button,
.st-key-upload_bubble [data-testid="stNumberInput"] div[data-baseweb="input"],
.st-key-options_bubble [data-testid="stNumberInput"] div[data-baseweb="input"],
.st-key-upload_bubble input, .st-key-options_bubble input,
.st-key-upload_bubble [data-testid="stNumberInputStepDown"],
.st-key-upload_bubble [data-testid="stNumberInputStepUp"],
.st-key-options_bubble [data-testid="stNumberInputStepDown"],
.st-key-options_bubble [data-testid="stNumberInputStepUp"] {
    background: #fbfaf7 !important;
    color: #111111 !important;
    border-color: rgba(0, 0, 0, 0.15) !important;
}

/* Streamlit's built-in "200MB per file" dropzone caption isn't
   independently configurable -- relabelled by hiding its own text and
   supplying the replacement via ::after, matching its original size/color. */
.st-key-upload_bubble [data-testid="stFileUploaderDropzoneInstructions"] span {
    font-size: 0;
}
.st-key-upload_bubble [data-testid="stFileUploaderDropzoneInstructions"] span::after {
    content: "200MB file limit • KMZ, KML";
    font-size: 14px;
    color: rgb(17, 17, 17);
    font-family: 'Inter', sans-serif;
    font-weight: 400;
}

/* Chrome's default focus ring stacks on top of the thin custom border above
   whenever a number input is actively focused, reading as a second, thicker
   outline. Suppress just the browser's own ring; our border stays. */
.st-key-upload_bubble [data-testid="stNumberInput"] *:focus,
.st-key-upload_bubble [data-testid="stNumberInput"] *:focus-visible,
.st-key-options_bubble [data-testid="stNumberInput"] *:focus,
.st-key-options_bubble [data-testid="stNumberInput"] *:focus-visible {
    outline: none !important;
    box-shadow: none !important;
}

/* The checkbox's visible box is a separate <div> next to the (invisible)
   real <input>, not the input itself -- style that div instead, and only
   for the unchecked case (:has() lets us reach it from the input's state)
   so the checked/red styling is untouched. */
.st-key-upload_bubble [data-testid="stCheckbox"]:has(input:not(:checked)) div[class*="ew2p8o3"],
.st-key-options_bubble [data-testid="stCheckbox"]:has(input:not(:checked)) div[class*="ew2p8o3"] {
    background-color: #fbfaf7 !important;
    border: 1px solid rgba(0, 0, 0, 0.35) !important;
}

.st-key-bottom_bar {
    position: fixed;
    left: 50%;
    bottom: 1.4rem;
    transform: translateX(-50%);
    z-index: 2;
    background: rgba(242, 239, 233, 0.65);
    backdrop-filter: blur(12px);
    border: 1px solid rgba(0, 0, 0, 0.08);
    border-radius: 999px;
    padding: 0.5rem 1.4rem;
    max-width: 94vw;
    color: #111111;
    font-size: 0.82rem;
    /* Fixed at the height it reaches once the summary/download row appears,
       so it no longer visibly grows from a thin pill when a scan completes;
       the placeholder text before that centers within the same size. */
    min-height: 58px;
    display: flex;
    align-items: center;
}
.st-key-bottom_bar > div { width: 100%; }
/* Force vertical centering through every layer of Streamlit's own wrapper
   hierarchy (layout wrapper > horizontal block > column > vertical block >
   element container) -- any single one of them keeping its default
   block/stretch alignment is enough to knock the text off-center. */
.st-key-bottom_bar [data-testid="stLayoutWrapper"],
.st-key-bottom_bar [data-testid="stHorizontalBlock"],
.st-key-bottom_bar [data-testid="stColumn"],
.st-key-bottom_bar [data-testid="stVerticalBlock"],
.st-key-bottom_bar [data-testid="stVerticalBlockBorderWrapper"],
.st-key-bottom_bar [data-testid="stElementContainer"] {
    display: flex !important;
    align-items: center !important;
    margin: 0 !important;
}
.st-key-bottom_bar .stMarkdown p {
    color: #111111 !important;
    margin: 0;
    white-space: nowrap;
    display: flex;
    align-items: center;
    gap: 0.9rem;
}
/* The text column's own layout box (only present once st.columns is in
   play, i.e. once a result exists) comes out shorter than its rendered
   text -- a Streamlit flex-wrapper quirk unrelated to any of the alignment
   rules above -- which otherwise leaves the text sitting visibly lower
   than the button next to it. Nudge it up by the measured gap. The
   placeholder text (no columns, no result yet) doesn't have this quirk,
   so it centers correctly on its own and must not get the same nudge. */
.st-key-bottom_bar [data-testid="stColumn"] .stMarkdown p {
    position: relative;
    top: -8px;
}
/* Generate KMZ + Download KMZ + the intro popup's "Got it": same header
   font treatment as the bubble titles, same reddish-pink fill, fully
   pill-shaped, sized to their text instead of stretching to fill the
   bubble/bar/dialog. Download KMZ gets black text instead of white --
   everything else about all three buttons matches. */
.st-key-upload_bubble .stButton > button,
.st-key-bottom_bar .stDownloadButton > button,
[data-testid="stDialog"] .stButton > button {
    font-family: 'Inter', sans-serif !important;
    text-transform: uppercase;
    letter-spacing: 2px;
    font-weight: 600;
    font-size: 0.72rem !important;
    background: #ff4b4b !important;
    color: #ffffff !important;
    border: none !important;
    border-radius: 999px !important;
    padding: 0.5rem 1.3rem !important;
    width: auto !important;
    box-shadow: none !important;
}
.st-key-bottom_bar .stDownloadButton > button {
    color: #111111 !important;
}
.st-key-upload_bubble .stButton > button:hover,
.st-key-bottom_bar .stDownloadButton > button:hover,
[data-testid="stDialog"] .stButton > button:hover {
    background: #ff6b6b !important;
}
</style>
""", unsafe_allow_html=True)

with st.container(key="corner_label"):
    st.markdown("Pipeline Scanner")

with st.container(key="corner_signature"):
    st.markdown("Made by Noelle Pellicane :) [github.com/njp-glitch](https://github.com/njp-glitch)")

with st.container(key="options_bubble"):
    st.markdown('<p class="bubble-header">Scan options</p>', unsafe_allow_html=True)
    radius = st.number_input(
        "Search radius (miles)", min_value=0.05, max_value=10.0, value=0.75, step=0.05
    )

    st.markdown("**Feature types to include**")
    want_power = st.checkbox("Power lines", value=True)
    want_pipeline = st.checkbox("Other pipelines", value=True)
    want_substation = st.checkbox("Substations", value=True)

    # Fixed at 0 ft: a feature is only "crossing"/"inside" if it actually
    # touches the route/area geometry, not just comes close to it.
    crossing_tol_ft = 0.0

include = set()
if want_power:
    include.add("power")
if want_pipeline:
    include.add("pipeline")
if want_substation:
    include.add("substation")

if "result" not in st.session_state:
    st.session_state.result = None

with st.container(key="upload_bubble"):
    st.markdown('<p class="bubble-header">Upload</p>', unsafe_allow_html=True)
    uploaded = st.file_uploader("Pipeline route or area (KMZ or KML)", type=["kmz", "kml"])
    run_clicked = st.button("Generate KMZ", type="primary")

    if run_clicked:
        if uploaded is None:
            st.error("Upload a KMZ/KML file first.")
        elif not include:
            st.error("Select at least one feature type.")
        else:
            with tempfile.TemporaryDirectory() as tmpdir:
                in_path = os.path.join(tmpdir, uploaded.name)
                with open(in_path, "wb") as f:
                    f.write(uploaded.getbuffer())

                status = st.status("Reading input...", expanded=True)
                try:
                    geom_wgs84, kind, route_name = read_kmz_geom(in_path)
                    length_mi = None
                    if kind == "line":
                        lonlat = list(geom_wgs84.coords)
                        geod = Geod(ellps="WGS84")
                        length_mi = sum(
                            geod.inv(lo1, la1, lo2, la2)[2]
                            for (lo1, la1), (lo2, la2) in zip(lonlat, lonlat[1:])
                        ) / MILES_TO_M
                        status.write(f"Route **{route_name}**: {len(lonlat)} vertices, {length_mi:.2f} miles")
                    else:
                        lonlat = list(geom_wgs84.exterior.coords)
                        status.write(f"Area **{route_name}**: polygon with {len(lonlat)} vertices")

                    geom_wgs84, geom_m, corridor_wgs84, corridor_m, to_meters = build_corridor(geom_wgs84, radius)

                    key = cache_key(lonlat, radius, include, kind)
                    cpath = cache_path_for_key(CACHE_DIR, key)
                    elements = load_cache(cpath, key)
                    incomplete = None   # set to a human-readable reason if partial

                    if elements is not None:
                        status.write(f"Using cached data ({len(elements)} elements, refetched weekly) -- no network calls needed.")
                    else:
                        status.write("Checking that this network can reach OpenStreetMap...")
                        mirrors, notes = preflight_overpass()
                        for note in notes:
                            status.write(f"  {note}")
                        if not mirrors:
                            raise OverpassUnreachable(
                                "No Overpass mirror is reachable from this network. This tool "
                                "needs outbound HTTPS to overpass-api.de, lz4.overpass-api.de, "
                                "or overpass.kumi.systems -- ask IT to allow them."
                            )

                        chunks = build_query_chunks(lonlat) if kind == "line" else build_grid_chunks(corridor_wgs84)
                        status.write(f"Querying OpenStreetMap in {len(chunks)} chunk(s) "
                                     f"via {len(mirrors)} reachable mirror(s)...")
                        progress = st.progress(0.0)

                        def on_progress(idx, total, n_chunk, n_unique, from_cache):
                            progress.progress(idx / total)
                            src = "cached" if from_cache else f"{n_chunk} elements"
                            status.write(f"chunk {idx}/{total}: {src} ({n_unique} unique so far)")

                        try:
                            elements, failed, n_cached = fetch_all(
                                chunks, include, progress_cb=on_progress,
                                mirrors=mirrors, cache_dir=CACHE_DIR,
                            )
                        except OverpassUnreachable as e:
                            # Salvage: every chunk fetched before the abort is already on
                            # disk, so build what we can rather than binning the lot.
                            if not e.elements:
                                raise
                            elements, failed, n_cached = e.elements, [], 0
                            incomplete = (
                                f"stopped after {e.done} of {e.total} chunk(s) -- {e}"
                            )
                            status.write(f"Stopped early: {e}")

                        progress.progress(1.0)
                        if n_cached:
                            status.write(f"Fetched {len(elements)} unique elements "
                                         f"({n_cached} of {len(chunks)} chunk(s) resumed from cache).")
                        elif incomplete is None:
                            status.write(f"Fetched {len(elements)} unique elements.")

                        if failed:
                            incomplete = (f"{len(failed)} of {len(chunks)} chunk(s) could not "
                                          f"be fetched")
                            status.write(f"{incomplete} -- those areas are incomplete.")

                        if incomplete is None:
                            save_cache(cpath, key, elements)

                    crossing_tol_m = crossing_tol_ft / 3.28084
                    results = process_elements(elements, corridor_m, geom_m, to_meters, crossing_tol_m)

                    counts = {
                        cat: (len(results[cat]), sum(1 for r in results[cat] if r["is_crossing"]))
                        for cat in results
                    }
                    status.write(
                        "  |  ".join(
                            f"{cat}: {n} total, {c} crossing"
                            for cat, (n, c) in counts.items() if cat in {"power_line", "pipeline", "substation"}
                        )
                    )

                    out_name = os.path.splitext(uploaded.name)[0] + "_Existing.kmz"
                    out_path = os.path.join(tmpdir, out_name)
                    render_kmz(route_name, geom_wgs84, kind, corridor_wgs84, results, include, out_path, crossing_tol_ft)
                    with open(out_path, "rb") as f:
                        kmz_bytes = f.read()

                    status.update(
                        label="Done (partial)" if incomplete else "Done",
                        state="complete", expanded=bool(incomplete),
                    )

                    st.session_state.result = {
                        "route_name": route_name,
                        "kind": kind,
                        "length_mi": length_mi,
                        "counts": counts,
                        "kmz_bytes": kmz_bytes,
                        "out_name": out_name,
                        "include": include,
                        "geom_wgs84": geom_wgs84,
                        "corridor_wgs84": corridor_wgs84,
                        "results": results,
                        "incomplete": incomplete,
                    }
                    st.rerun()
                except OverpassUnreachable as e:
                    # A network problem, not a bug -- show it as plain English rather
                    # than a traceback the user can't act on.
                    status.update(label="Couldn't reach OpenStreetMap", state="error")
                    st.error(
                        f"{e}\n\nThis usually means a firewall or proxy on this network is "
                        f"blocking the OpenStreetMap data service. The same file may work "
                        f"fine on a different connection."
                    )
                except Exception as e:
                    status.update(label="Failed", state="error")
                    st.exception(e)

with st.container(key="legend_bubble"):
    st.markdown('<p class="bubble-header">Legend</p>', unsafe_allow_html=True)
    legend_items = [
        (ROUTE_COLOR, "Proposed pipeline", "line"),
        (CATEGORY_COLOR["power_line"], "Power lines", "line"),
        (CATEGORY_COLOR["pipeline"], "Other pipelines", "line"),
        (SUBSTATION_COLOR, "Substations", "dot"),
    ]
    swatch_style = {
        "line": "width: 20px; height: 4px; border-radius: 2px;",
        "dot": "width: 12px; height: 12px; border-radius: 50%;",
    }
    rows = "".join(
        f'<div class="legend-row">'
        f'<span class="legend-swatch" style="{swatch_style[shape]} background: {color};"></span>'
        f'<span>{label}</span>'
        f'</div>'
        for color, label, shape in legend_items
    )
    st.markdown(rows, unsafe_allow_html=True)

result = st.session_state.result

if result and result.get("incomplete"):
    # Survives the st.rerun() above, which discards anything drawn before it.
    st.warning(
        f"**Partial result** -- {result['incomplete']}.\n\n"
        f"This KMZ is built from the data that did come back, so parts of the corridor "
        f"may be missing features. Every chunk that succeeded is cached: click "
        f"**Generate KMZ** again to retry only the gaps -- it will pick up where it "
        f"left off instead of starting over."
    )

with st.container(key="bottom_bar"):
    if result:
        subtitle = f"{result['length_mi']:.2f} mi" if result["kind"] == "line" else "area of interest"
        labels = {"power_line": "Power", "pipeline": "Pipelines", "substation": "Substations"}
        include_key = {"power_line": "power", "pipeline": "pipeline", "substation": "substation"}
        parts = []
        for cat in ["power_line", "pipeline", "substation"]:
            if include_key[cat] in include:
                n, c = result["counts"].get(cat, (0, 0))
                parts.append(f"{labels[cat]} {n} ({c} crossing)")
        text_col, btn_col = st.columns([5, 2])
        with text_col:
            st.markdown(
                '<span class="bubble-header" style="margin: 0;">Summary</span>'
                f"<span><strong>{result['route_name']}</strong> · {subtitle} &nbsp;—&nbsp; "
                + "   ".join(parts) + "</span>",
                unsafe_allow_html=True,
            )
        with btn_col:
            # Re-render (not re-fetch -- no network call, just local KMZ
            # formatting from the data already fetched) on every toggle, so
            # the download always matches the currently-checked feature
            # types/what's currently drawn on the map.
            with tempfile.TemporaryDirectory() as dl_tmpdir:
                dl_path = os.path.join(dl_tmpdir, result["out_name"])
                render_kmz(
                    result["route_name"], result["geom_wgs84"], result["kind"],
                    result["corridor_wgs84"], result["results"], include,
                    dl_path, crossing_tol_ft,
                )
                with open(dl_path, "rb") as f:
                    live_kmz_bytes = f.read()
            st.download_button(
                "Download KMZ",
                data=live_kmz_bytes,
                file_name=result["out_name"],
                mime="application/vnd.google-earth.kmz",
            )
    else:
        st.markdown("Upload a route and click **Generate KMZ** to begin.")

if result:
    fmap = build_folium_map(
        result["route_name"], result["geom_wgs84"], result["kind"],
        result["corridor_wgs84"], result["results"], include,
    )
else:
    fmap = make_base_map([39.8283, -98.5795], zoom_start=4)

st_folium(fmap, width=None, height=800, returned_objects=[])
