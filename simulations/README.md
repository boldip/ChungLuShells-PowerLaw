# Synthetic experiments

Code behind the synthetic experiments of the paper: the mean-field
approximation of the main shells (Section "Mean-field approximation and
numerical simulations", Algorithm 1), and the harmonic centrality of
Chung-Lu graphs, with the lower bound of Theorem `thm:harmonic-centrality`
and the rooted exploration of Algorithm 2 (Section "Harmonic centrality
from the main shell structure").

## Contents

| File | What it does |
|---|---|
| `utils.py` | Shared helpers: shells, mean-field shell sizes, harmonic estimates, plotting |
| `chung_lu.py` | Power-law Chung-Lu graphs with w_i = (n/i)^(1/(gamma-1)): asymptotic and mean-field shell sizes (Algorithm 1), sampled shell sizes and harmonic centralities |
| `chung_lu_rooted.py` | As `chung_lu.py`, plus the rooted prediction of the distribution of harmonic centrality (Algorithm 2) |
| `shell_split.py` | Harmonic centrality by shell, with the first shell split by adjacency to vertex 1 |
| `generic.py` | The same analysis for an arbitrary random-graph generator (a networkx expression) |
| `output/` | The outputs (text and figures) of the commands below, as used in the paper |

All graphs are sampled with `networkx.expected_degree_graph`, that is,
p_ij = min(w_i w_j / S, 1). A run with `--seed s` and `--sample k`
draws the k graphs from `random.Random(s)`, so `chung_lu.py`,
`chung_lu_rooted.py` and `shell_split.py` with the same n, gamma and
seed use the same graphs. The seeds (42 for the shell-size tables, 68 for the
harmonic-centrality figures) were fixed when the experiments were first
run. In the outputs, "a ± b" is the mean and the
standard deviation over the samples (shell sizes) or over the vertices
of the shell, pooled over the samples (harmonic centralities). The
smoothed curves of the figures are Gaussian kernel density estimates.

## Reproducing the paper

Python 3 with `numpy`, `scipy`, `networkx` and `matplotlib` is needed
(the outputs were produced with Python 3.15, numpy 2.5, scipy 1.18,
networkx 3.7, matplotlib 3.11). Run from this directory.

Tables and figures are named by their LaTeX labels in `paper.tex`, since
their numbers change as the paper is edited.

| Paper | Command | Time |
|---|---|---|
| Tables `tab:mfvsmc` and `tab:mfvsasympt` (mean field vs Monte Carlo, vs asymptotics), one row per n | `for n in 10 100 1000; do ./chung_lu.py $n 2.5 --sample 100 --seed 42 > output/mc-$n-2.5-42.txt; done`, then `./chung_lu.py 10000 2.5 --sample 20 --seed 42`, `./chung_lu.py 100000 2.5 --sample 10 --seed 42`, `./chung_lu.py 1000000 2.5 --sample 3 --seed 42` (outputs `output/mc-<n>-2.5-42.txt`) | about 15 minutes |
| Table `tab:mfvsasympt-large` (mean field vs asymptotics, n up to 10^9), one row per n | `for e in 1 2 3 4 5 6 7 8 9; do ./chung_lu.py $((10**e)) 2.5 --seed 42; done` | n = 10^9 needs about 25 GB of memory and well over a quarter of an hour |
| Figure `fig:harmonic-centrality-2.1` (top) and Table `tab:harmonic-centrality-2.1`, gamma = 2.1 | `./chung_lu_rooted.py 10000 2.1 --sample 5 --seed 68 --harmonic --plot output/hc-1E4-2.1-68-rooted.png --plot-mean-field --plot-rooted --rooted-bins 50 --sample-bins 50 --figsize 12 8 --dpi 120 > output/hc-1E4-2.1-68-rooted.txt` | about 7 minutes |
| Figure `fig:harmonic-centrality-2.1` (bottom), gamma = 2.1 | `./shell_split.py 10000 2.1 68 5 output/hc-1E4-2.1-68-split.png > output/hc-1E4-2.1-68-split.txt` | about 7 minutes |
| Figure `fig:harmonic-centrality-2.8` and Table `tab:harmonic-centrality-2.8`, gamma = 2.8 | `./chung_lu_rooted.py 10000 2.8 --sample 5 --seed 68 --harmonic --plot output/hc-1E4-2.8-68-rooted.png --plot-mean-field --plot-rooted --rooted-bins 50 --sample-bins 50 --figsize 12 8 --dpi 120 > output/hc-1E4-2.8-68-rooted.txt` | about 5 minutes |
| Figure `fig:harmonic-centrality-many-humps` (a non-power-law graph with many humps) | `./generic.py "nx.expected_degree_graph([200.0]*5 + [2.5]*9995, seed=\$)" --harmonic --seed 42 --plot output/many-humps.png --plot-mean-field > output/many-humps.txt` | about a minute |

Where to read the numbers in the outputs:

- `shell_sizes (mean field)` and `shell_sizes (asymptotic)`: the
  mean-field (Algorithm 1) and asymptotic shell sizes (the first three tables above);
  `shell_sizes (sampled)`: the Monte Carlo ones (Table `tab:mfvsmc`).
- `harmonic_centrality (MF estimation)`: for each shell, the lower bound
  of Theorem `thm:harmonic-centrality` evaluated at the mean-field shell
  sizes, and the shell's fraction of the ball ("Mean-field" columns of
  Tables `tab:harmonic-centrality-2.1` and `tab:harmonic-centrality-2.8`); `harmonic_centrality (sampled)`: mean ± standard
  deviation of the actual harmonic centralities of the shell, and its
  fraction ("Monte Carlo" columns).
- `harmonic_centrality (rooted prediction, giant component)`,
  `giant component fraction`, `KS distance` and the timings: the numbers
  quoted in the text for the rooted prediction of Algorithm 2 (with its
  default parameters kappa = 1 (the switch factor, option --rooted-switch), G = 2, 64 singleton classes and 128
  logarithmic classes).
- `shell_split.py`: the modes of each sample, eta^2 for the shells, for
  the layers from vertex 1 and for the shells with V(1) split, and the
  pooled size, mean and standard deviation of each group (Figure
  `fig:harmonic-centrality-2.1`, bottom, and the text around it).
