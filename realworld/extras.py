#!/usr/bin/env python3

"""
    Numbers quoted in the text of the section "Experiments on real-world networks"
    that are not printed by shells.py, baselines.py or robustness.py:

    - for every graph, the fraction of vertices of degree one, and the
      expected fraction of isolated vertices in the Chung-Lu graph that has
      the degrees of the graph as weights (computed exactly, as the mean
      over the vertices of prod_j (1 - min(w_i w_j / S, 1)), grouping the
      vertices by degree);
    - for every graph, the number of vertices of degree at least sqrt(2m)
      (the analogue of the certified clique) and their edge density;
    - for every AS snapshot, how many of CAIDA's top-tier carriers are in
      the greedy clique;
    - eta^2 of the shells, of the distance layers from the vertex of
      largest degree, and of the two together (Twitch, AS 2004, AS 2026);
    - for every AS snapshot, the share of peering links among all the links,
      and the median share of peering links among the links of the members
      of the greedy clique and of CAIDA's top-tier carriers;
    - for AS 2026, the modes of the harmonic centrality of V(1) and V(2),
      and the split of V(1) by adjacency to the vertex of largest degree
      (Hurricane Electric, AS 6939).
"""

import os
import sys

import numpy as np
import pandas as pd
from scipy.signal import find_peaks
from scipy.stats import gaussian_kde

from graphs import GRAPHS, HERE, load, load_harmonic, tier1
from shells import greedy_clique, shells


def eta2(x, g):
    _, inv, cnt = np.unique(g, return_inverse=True, return_counts=True)
    s, s2 = np.bincount(inv, x), np.bincount(inv, x * x)
    return 1 - (s2 - s * s / cnt).sum() / (len(x) * x.var())


def isolated_fraction(deg):
    w, c = np.unique(deg[deg > 0], return_counts=True)
    S = deg.sum()
    P = np.minimum(np.outer(w, w) / S, 1.0)
    with np.errstate(divide="ignore"):
        L = np.maximum(np.log1p(-P), -1e6)  # p = 1 (capped pairs): probability 0, kept finite
    logp = L @ c - np.diag(L)  # every other vertex, by degree class (excluding the vertex itself)
    return float((c * np.exp(logp)).sum() / c.sum())


def peering(name, clique, t1):
    """Share of peering links (relationship 0 in CAIDA's serial-1 files),
    overall and, as a median over the vertices, for the clique and the tier-1."""
    e = pd.read_csv(os.path.join(HERE, "raw", GRAPHS[name]), sep="|", comment="#", header=None).values
    e = e[e[:, 0] != e[:, 1]]
    peer = e[:, 2] == 0
    ends = np.concatenate([e[:, 0], e[:, 1]])
    p2 = np.concatenate([peer, peer]).astype(float)
    ids, inv = np.unique(ends, return_inverse=True)
    share = np.bincount(inv, p2) / np.bincount(inv)
    med = lambda S: np.median(share[np.searchsorted(ids, S)])
    return f"peering share of links {peer.mean():.2f}, median in the greedy clique {med(clique):.2f}, among tier-1 {med(t1):.2f}"


def modes(x):
    xs = np.linspace(np.quantile(x, .005), np.quantile(x, .995), 600)
    y = gaussian_kde(x)(xs)
    peaks, _ = find_peaks(y, prominence=0.05 * y.max())
    return np.round(xs[peaks]).astype(int).tolist()


def main():
    names = sys.argv[1:] or ["twitch"] + sorted(g for g in GRAPHS if g != "twitch")
    for name in names:
        ids, A = load(name)
        deg = np.asarray(A.sum(1)).ravel()
        C = greedy_clique(A, deg)
        line = f"{name}: degree one {(deg == 1).mean():.3f}, isolated in Chung-Lu {isolated_fraction(deg):.3f}"
        T = np.flatnonzero(deg >= np.sqrt(deg.sum()))
        line += f", degree >= sqrt(2m): {len(T)} vertices, density {A[T][:, T].nnz / (len(T) * (len(T) - 1)):.2f}"
        if name != "twitch":
            t1 = tier1(name)
            line += f", tier-1 in the greedy clique {np.isin(t1, ids[C]).sum()}/{len(t1)}"
            line += ", " + peering(name, ids[C], t1)
        print(line)
        if name in ("twitch", "as-2004", "as-2026"):
            h = load_harmonic(name, ids)
            d = shells(A, C)
            ball = d >= 0
            top = int(np.argmax(deg))
            dt = shells(A, [top])[ball]
            x, s = h[ball], d[ball]
            print(f"    eta^2: shells {eta2(x, s):.3f}, layers from the top vertex {eta2(x, dt):.3f}, "
                  f"both {eta2(x, s * 100 + dt):.3f}")
            if name == "twitch":
                print(f"    modes: all {modes(x)}, V(1) {modes(x[s == 1])}, V(2) {modes(x[s == 2])}")
                for lo, hi in ((50000, 58000), (60000, 66000)):
                    w = (x >= lo) & (x < hi)
                    print(f"    harmonic in [{lo}, {hi}): V(1) {(s[w] == 1).mean():.2f}, V(2) {(s[w] == 2).mean():.2f}")
            if name == "as-2026":
                adj = np.zeros(len(deg), dtype=bool)
                adj[A.indices[A.indptr[top]:A.indptr[top + 1]]] = True
                for k in (1, 2):
                    print(f"    V({k}): {(s == k).sum()} vertices, modes {modes(x[s == k])}")
                v1 = d == 1
                print(f"    V(1) adjacent to AS{ids[top]}: {(v1 & adj).sum()} vertices, mean {h[v1 & adj].mean():.0f}; "
                      f"not adjacent: {(v1 & ~adj).sum()} vertices, mean {h[v1 & ~adj].mean():.0f}")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
