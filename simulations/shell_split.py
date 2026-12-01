#!/usr/bin/env python3

"""
    Harmonic centrality of the vertices of the giant component of Chung-Lu
    graphs, grouped by shell, with the first shell V(1) split into the
    vertices adjacent and not adjacent to vertex 1 (the vertex of largest
    weight). The graphs are those of chung_lu.py with the same n, gamma and
    seed (and the same number of samples).

    Usage: shell_split.py n gamma seed samples figure.png
    Prints, for each sample, the modes of the (Gaussian-KDE smoothed)
    distribution and eta^2 for three groupings, and, pooled over the
    samples, size, mean and standard deviation of each group; draws the
    pooled histogram stacked by group.
"""

import random
import sys

import matplotlib
import networkx as nx
import numpy as np
from scipy.signal import argrelmax
from scipy.sparse.csgraph import shortest_path
from scipy.stats import gaussian_kde

matplotlib.use("Agg")
import matplotlib.pyplot as plt

from chung_lu import all_params, certified_clique_size

GROUPS = ["$V(0)$", "$V(1)$, adjacent to vertex 1", "$V(1)$, not adjacent to vertex 1", "$V(2)$", "$V(3)$ and beyond"]


def distance_from(A, sources):
    return shortest_path(A, unweighted=True, directed=False, indices=sources).reshape(len(sources), -1).min(0)


def harmonic(A, block=1000):
    n = A.shape[0]
    H = np.zeros(n)
    for s in range(0, n, block):
        D = shortest_path(A, unweighted=True, directed=False, indices=np.arange(s, min(s + block, n)))
        with np.errstate(divide="ignore"):
            H[s:s + block] = np.where((D > 0) & np.isfinite(D), 1.0 / D, 0.0).sum(1)
    return H


def eta2(x, g):
    _, inv, cnt = np.unique(g, return_inverse=True, return_counts=True)
    s, s2 = np.bincount(inv, x), np.bincount(inv, x * x)
    return 1 - (s2 - s * s / cnt).sum() / (len(x) * x.var())


def main():
    n, gamma, seed, samples, figure = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    params = all_params(n, gamma)
    t = certified_clique_size(params)
    rng = random.Random(seed)  # Same sequence of graphs as chung_lu.py
    pooled = {g: [] for g in GROUPS}
    for i in range(samples):
        G = nx.expected_degree_graph(params["w"], seed=rng.randint(0, 2**32 - 1))
        G.remove_edges_from(nx.selfloop_edges(G))  # Loops do not change distances
        A = nx.to_scipy_sparse_array(G, nodelist=range(n), format="csr")
        d = distance_from(A, list(range(t)))
        ball = np.isfinite(d)
        H = harmonic(A)
        adj = A[[0]].toarray().ravel() > 0
        g = np.select([d == 0, (d == 1) & adj, d == 1, d == 2], [0, 1, 2, 3], 4)
        for k, name in enumerate(GROUPS):
            pooled[name].extend(H[ball & (g == k)])
        x = H[ball]
        xs = np.linspace(x.min(), x.max(), 600)
        modes = xs[argrelmax(gaussian_kde(x)(xs), order=10)[0]]
        print(f"sample {i}: giant={ball.sum()} clique={t} degree of vertex 1={int(A[[0]].sum())} "
              f"modes={np.round(modes).astype(int).tolist()}")
        print(f"    eta^2: shells {eta2(x, d[ball]):.3f}, layers from vertex 1 "
              f"{eta2(x, distance_from(A, [0])[ball]):.3f}, shells with V(1) split {eta2(x, g[ball]):.3f}")
        sys.stdout.flush()
    N = sum(len(v) for v in pooled.values())
    print(f"pooled over {samples} samples:")
    for name, v in pooled.items():
        v = np.array(v)
        print(f"    {name:36s} {len(v) / N:6.1%} mean {v.mean():8.1f} sd {v.std():6.1f}")
    plt.rcParams.update({"font.size": 12})
    fig, ax = plt.subplots(figsize=(6.4, 3.8))
    allx = np.concatenate([np.array(v) for v in pooled.values()])
    ax.hist([pooled[name] for name in GROUPS], bins=np.histogram_bin_edges(allx, bins=80), stacked=True, label=GROUPS)
    ax.set_xlabel("Harmonic centrality")
    ax.set_ylabel(f"Vertices ({samples} samples)")
    ax.legend(fontsize=10)
    fig.tight_layout()
    fig.savefig(figure, dpi=150)


if __name__ == "__main__":
    main()
