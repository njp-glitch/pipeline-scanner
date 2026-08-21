# Pipeline Scanner

**[Try it live](https://pipeline-scanner.streamlit.app/)**

![Scan results for a 29.6 mile demo route through the Permian Basin](docs/scan-results.jpg)

## Why I built it

As an intern at a large construction consultant firm, I was frequently handed the exciting task of manually tracing lines on a KMZ to represent existing pipelines and power lines along a given route. This was mainly for AC interference studies, or just to confirm we knew about all the existing infrastructure we might run into when building a new pipeline.

For some areas in dense gas country, this would take days, depending on how long the route was. I had Google Earth open on one monitor and OpenInfraMap on the other, and I would try to capture all the pipelines as accurately as I could on my Google Earth KMZ, but despite my best efforts, I'm sure some slipped through.

I had a hunch there would be a better, faster way to do this, so I turned to Claude and got to work. I wanted something that would take in a KMZ of a line or polygon and return a KMZ with all the existing utilities in the area around my line.

This app can do in minutes, and sometimes seconds, what would have taken me half a day of work.

## What it does

Pipeline Scanner is a Streamlit app that takes a route or area of interest exported from Google Earth Pro as a KMZ/KML, builds a search corridor around it (centered on the route's own centroid), then queries the OpenStreetMap Overpass API for power lines, substations, and pipelines inside that corridor. To keep those queries from timing out, long routes get densified and split into bounding-box chunks capped around 0.12 degrees a side, each fetched independently with recursive subdivision (up to two levels). Each returned feature gets classified as crossing the route or merely running parallel to it, and the results are rendered both as an interactive Folium map in the browser and as a downloadable, color-coded, foldered KMZ with popups linking back to the source OpenStreetMap and OpenInfraMap records.

<details>
<summary>What it looks like before you upload anything</summary>

![The app's first run instructions dialog](docs/app-intro.jpg)

</details>

## Reading the output for AC work

## The parts that were actually hard

Getting the corridor width right. If you buffer in raw WGS84 degrees you get an oval that's wrong by as much as 40% depending on how far north you are. So the app spins up a per route azimuthal equidistant projection centered on that route's own centroid, does the buffer there in meters, and converts back. Distances get measured geodesically with pyproj.Geod. A 0.75 mile radius is 0.75 miles in Texas and in Alaska.

Splitting up the requests. Overpass will time out or flatly refuse on a big bounding box. So a long route gets densified until no two vertices are more than 4 miles apart, then chopped into boxes no wider than about 0.12 degrees a side. Each box is fetched on its own, and if one still fails it gets recursively subdivided up to two more levels before the app gives up on it.

Checking the mirrors before committing. Discovering a dead mirror halfway through a run, after eating a 100 second timeout, is miserable. So the app probes all three Overpass mirrors up front and starts work as soon as two of them answer. The list includes overpass.kumi.systems on purpose, because the other two are the same operator. If your network can't reach one it can't reach the other, so an actually independent fallback is the only kind worth having.

Caching at two levels. Results are cached per run, keyed on the route geometry plus radius plus feature types, and also per chunk, keyed on the bounding box plus feature types. That second layer is the useful one: change your mind about which feature types you want, or nudge the route slightly, and most of the previous fetch gets reused instead of thrown away. The cache lives in the system temp directory so a read only deploy host can never crash the app trying to write to it.

Knowing when to quit. A run gets a hard 25 minute wall clock cap and bails after three network failures in a row. A struggling Overpass shouldn't leave someone staring at a spinner forever.

## Built with

Shapely does the geometry, buffering, and the intersection and distance predicates. pyproj handles the projection transforms and geodesic distance. simplekml generates the KMZ with its styles, folders, and HTML popups. Folium and streamlit-folium render the interactive result map. Streamlit runs the UI, file upload, and session state. The infrastructure data itself comes from the Overpass API.

## Running it yourself

```bash
git clone https://github.com/njp-glitch/pipeline-scanner.git
cd pipeline-scanner
pip install -r requirements.txt
streamlit run streamlit_app.py
```

That opens at `http://localhost:8501`. There are three files in [`samples/`](samples) to try it on:

| File | Type | Size |
|---|---|---|
| `demo_route_west_texas.kmz` | route | 29.6 mi across the Permian Basin |
| `demo_route_gulf_coast.kmz` | route | 17.9 mi through the Houston industrial corridor |
| `demo_area_of_interest.kmz` | area | 24.8 sq mi west of Odessa, TX |

## Where the data comes from

Infrastructure data is from [OpenStreetMap](https://www.openstreetmap.org/copyright), copyright OpenStreetMap contributors, licensed under the [Open Database License](https://opendatacommons.org/licenses/odbl/). It's the same dataset behind [OpenInfraMap](https://openinframap.org).

## License

MIT, see [LICENSE](LICENSE).
