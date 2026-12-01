# Real-world networks

Code and data behind the section "Experiments on real-world networks" of the
paper: the shells around the central clique, and the harmonic
centrality of their vertices, in the Twitch Gamers social network and
in six snapshots of the Internet graph at the level of autonomous
systems, compared with what the mean-field approximation of the paper
predicts from the degree sequence alone.

## Contents

| File | What it does |
|---|---|
| `fetch.sh` | Downloads the raw data into `raw/` (about 100 MB, not part of the repository) |
| `graphs.py` | Loads the graphs: undirected, simple, vertices numbered by increasing original identifier |
| `harmonic.py` | Exact harmonic centrality (breadth-first visits from all vertices) |
| `harmonic/NAME.tsv` | Its output: one line `identifier<TAB>harmonic` per vertex |
| `shells.py` | Greedy clique, shells, mean-field prediction, lower bound, table and figure of the paper |
| `robustness.py` | Robustness checks of the AS graph: without Hurricane Electric, CAIDA serial-2 data, degree-preserving rewirings (fixed seed) |
| `baselines.py` | Baselines for eta^2: shells against the degree, the k-core index, the access to hubs (largest neighbour degree, 2-hop reach, also in groups of exactly the shell sizes), layers from the top-degree vertices and from random seeds (fixed seed per graph); R^2 of the linear fit of harmonic centrality on log 2-hop reach, without and with the shells |
| `extras.py` | The other numbers quoted in the text: degree-one and isolated fractions, top-tier carriers in the greedy clique, shells and distance from the top vertex, the two modes of V(1) in 2026 |
| `webdomain.py` | The web graph of the paper (symmetrized `uk-2014-tpd`): shells, mean-field shells, eta^2 of the shells and of the baselines on a sample of 4000 vertices with exact harmonic centrality, the fit on log 2-hop reach, the rooted exploration; saves the sample in `output/webdomain-sample.tsv` |
| `decomposition.py` | Harmonic centrality split into its first two terms (degree and 2-hop reach) and the paths of length at least 3; eta^2 of the shells and of the 2-hop reach on the latter (all graphs, and the web-graph sample) |
| `rooted.py` | The rooted exploration of the paper (from `../simulations`) run on the real graphs, against the exact harmonic centralities |
| `SHA256SUMS` | Checksums of the raw files used in the paper (verified by `fetch.sh`) |
| `output/` | The outputs of the commands below, as used in the paper |

The graphs are `twitch` and `as-2004`, `as-2008`, `as-2012`, `as-2016`,
`as-2020`, `as-2026`. Identifiers are the numeric ids of the Twitch
dataset and the AS numbers, respectively.

## Reproducing the paper

Python 3 with `numpy`, `scipy`, `pandas`, `networkx` and `matplotlib` is needed
(the outputs were produced with Python 3.15 and the versions pinned in
`../requirements.txt`: `pip install -r ../requirements.txt`).

```
./fetch.sh
./shells.py twitch as-2004 as-2026 --plot realworld-shells.pdf   # Figure (one panel per graph)
./shells.py                                                       # All the graphs: both tables
./shells.py as-2004 as-2008 as-2012 as-2016 as-2020 as-2026 \
    --seed caida                                                  # Shells around CAIDA's tier-1 clique
./shells.py as-2026 --members 20                                  # Who is in the clique and in each shell
PROCESSES=8 ./robustness.py                                       # Robustness table (a few minutes; PROCESSES limits memory)
./baselines.py                                                    # Baselines for eta^2 (about an hour)
./rooted.py                                                       # Rooted exploration on the real graphs (minutes)
./extras.py                                                       # Other numbers quoted in the text (minutes)
PROCESSES=8 ./webdomain.py                                        # The web graph (needs raw/uk-2014-tpd.arcs, see below; about half an hour)
PROCESSES=8 ./decomposition.py                                    # Decomposition of harmonic centrality (about an hour; after webdomain.py)
```

The web graph is not downloaded by `fetch.sh`. Download the BVGraph
`uk-2014-tpd-nat` (files `uk-2014-tpd-nat.graph` and
`uk-2014-tpd-nat.properties`) into `raw/` from the Laboratory for Web Algorithmics,
<https://law.di.unimi.it/webdata/uk-2014-tpd/>, check it against
`SHA256SUMS`, and export it as an arc list with the WebGraph tools
(<https://webgraph.di.unimi.it/>):

```
java -Xmx16g -cp "webgraph-jars/*" it.unimi.dsi.webgraph.ArcListASCIIGraph \
    raw/uk-2014-tpd-nat raw/uk-2014-tpd.arcs
```

`webdomain.py` symmetrizes the graph and removes its loops (the directed
graph has 18.2 million arcs, 1.4 million of which are loops); the result is
the symmetrized, loop-free graph of the paper, with 1 766 010
vertices and 15 283 718 edges. The arc list (about 400 MB) is not part
of the repository; the export above has 18 244 650 lines and SHA-256
`db554cf93cbbba95953786be05360327c70fede4d56bf39a07602f0a21cd95bf`
(produced with a WebGraph build of March 2015; the arc-list format has never changed, so any version gives the same file).

For each shell the script prints the mean-field and actual sizes (as
fractions of the connected component of the seed), the lower bound of
the harmonic-centrality theorem evaluated at the mean-field sizes (an
estimate) and at the actual sizes (a certified bound: the script checks
that every vertex of the shell satisfies it), and the minimum, mean and
standard deviation of the actual harmonic centralities; for each graph
it prints, among other things, the fraction of the component covered by
the mean-field shells and the fraction eta^2 of the variance of
harmonic centrality explained by the shell index. The harmonic centralities
in `harmonic/` are exact and are part of the repository, so
`harmonic.py` needs to be run only to recompute them: it takes minutes
for the AS graphs and about six core-hours for Twitch (it uses all the
cores: a quarter of an hour on 24 of them).

## Data sources

- The CAIDA AS Relationships Dataset, serial-1, snapshots of 1 January
  2004, 2008, 2012, 2016, 2020 and 2026, and serial-2, snapshot of 1
  January 2026 (used only by `robustness.py`),
  <https://www.caida.org/catalog/datasets/as-relationships/>. Two ASes
  are adjacent if the dataset lists a relationship (of any kind)
  between them. The names of the ASes come from the CAIDA AS
  Organizations Dataset (January 2026),
  <https://www.caida.org/catalog/datasets/as-organizations/>.
- B. Rozemberczki and R. Sarkar, *Twitch Gamers: a Dataset for
  Evaluating Proximity Preserving and Structural Role-based Node
  Embeddings*, arXiv:2101.03091, as distributed by SNAP,
  <https://snap.stanford.edu/data/twitch_gamers.html>.
- The graph of the top private domains of the 2014 crawl of the .uk web,
  `uk-2014-tpd-nat`, distributed by the Laboratory for Web Algorithmics,
  <https://law.di.unimi.it/webdata/uk-2014-tpd/> (see above for its export).

The raw files are downloaded from their sources and are not
redistributed here; their use is subject to the terms of the
respective providers (for CAIDA, the Acceptable Use Agreement). The
files in `harmonic/` are derived data computed by us.
