# Real-world networks

Code and data behind the subsection "Two real-world networks" of the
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

The graphs are `twitch` and `as-2004`, `as-2008`, `as-2012`, `as-2016`,
`as-2020`, `as-2026`. Identifiers are the numeric ids of the Twitch
dataset and the AS numbers, respectively.

## Reproducing the paper

Python 3 with `numpy`, `scipy`, `pandas` and `matplotlib` is needed.

```
./fetch.sh
./shells.py twitch as-2026 as-2004 --plot realworld-shells.pdf \
    --titles "Twitch gamers" "AS graph, January 2026"   # Table and figure
./shells.py                                             # All the graphs
./shells.py as-2026 --members 20                        # Who is in the clique and in each shell
```

Only the graphs that have a title are drawn. The harmonic centralities
in `harmonic/` are exact and are part of the repository, so
`harmonic.py` needs to be run only to recompute them: it takes minutes
for the AS graphs and about six core-hours for Twitch (it uses all the
cores: a quarter of an hour on 24 of them).

## Data sources

- The CAIDA AS Relationships Dataset, serial-1, snapshots of 1 January
  2004, 2008, 2012, 2016, 2020 and 2026,
  <https://www.caida.org/catalog/datasets/as-relationships/>. Two ASes
  are adjacent if the dataset lists a relationship (of any kind)
  between them. The names of the ASes come from the CAIDA AS
  Organizations Dataset (January 2026),
  <https://www.caida.org/catalog/datasets/as-organizations/>.
- B. Rozemberczki and R. Sarkar, *Twitch Gamers: a Dataset for
  Evaluating Proximity Preserving and Structural Role-based Node
  Embeddings*, arXiv:2101.03091, as distributed by SNAP,
  <https://snap.stanford.edu/data/twitch_gamers.html>.

The raw files are downloaded from their sources and are not
redistributed here; their use is subject to the terms of the
respective providers (for CAIDA, the Acceptable Use Agreement). The
files in `harmonic/` are derived data computed by us.
