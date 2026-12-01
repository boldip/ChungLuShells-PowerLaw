#!/usr/bin/env python3

"""
    Baselines for eta^2 (paragraph "Baselines" of the subsection "Two
    real-world networks" of the paper).

    eta^2 is the fraction of the variance of harmonic centrality explained
    by a grouping of the vertices (the correlation ratio), computed, as in
    shells.py, on the connected component of the greedy clique. For each
    graph the script compares the shells around the greedy clique with:
    the shells around CAIDA's tier-1 clique (AS graphs only); the distance
    layers from the vertex of largest degree; the degree, binned into as
    many equal-frequency bins as there are shells, and binned by
    floor(log2(degree)); the distance layers from a uniformly random vertex
    of the component, and from as many random vertices as the clique has
    (ten draws each, fixed seed). Finally, it gives eta^2 of the joint
    grouping (shell, log2-degree bin), which says how much the shells add
    to the degree and vice versa.
"""

import sys

import numpy as np

from graphs import GRAPHS, load, load_harmonic, tier1
from shells import greedy_clique, shells

SEED = 20261201
DRAWS = 10


def eta2(x, g):
    """Correlation ratio of x on the grouping g."""
    _, inv, cnt = np.unique(g, return_inverse=True, return_counts=True)
    s, s2 = np.bincount(inv, x), np.bincount(inv, x * x)
    return 1 - (s2 - s * s / cnt).sum() / (len(x) * x.var())


def groups(g):
    return len(np.unique(g))


def analyze(name, rng):
    ids, A = load(name)
    h = load_harmonic(name, ids)
    deg = np.asarray(A.sum(1)).ravel()
    C = greedy_clique(A, deg)
    d = shells(A, C)
    ball = d >= 0
    x, s, k = h[ball], d[ball], deg[ball]
    l2 = np.floor(np.log2(k)).astype(int)
    rows = [("shells (greedy clique)", eta2(x, s), groups(s))]
    if name != "twitch":
        t = shells(A, np.searchsorted(ids, tier1(name)))[ball]
        rows.append(("shells (CAIDA tier-1 clique)", eta2(x, t), groups(t)))
    hub = shells(A, [np.argmax(deg)])[ball]
    rows.append(("layers from the top-degree vertex", eta2(x, hub), groups(hub)))
    q = np.unique(np.quantile(k, np.linspace(0, 1, groups(s) + 1)[1:-1]))
    qb = np.searchsorted(q, k, side="right")
    rows.append(("degree, equal-frequency bins", eta2(x, qb), groups(qb)))
    rows.append(("degree, log2 bins", eta2(x, l2), groups(l2)))
    pool = np.flatnonzero(ball)
    one = [eta2(x, shells(A, [rng.choice(pool)])[ball]) for _ in range(DRAWS)]
    many = [eta2(x, shells(A, rng.choice(pool, len(C), replace=False))[ball]) for _ in range(DRAWS)]
    joint = eta2(x, s * 1000 + l2)
    print(f"{name}: N={ball.sum()} clique={len(C)}")
    for label, e, g in rows:
        print(f"    {label:40s} eta^2={e:.3f} ({g} groups)")
    for label, v in (("layers from a random vertex", one), (f"layers from {len(C)} random vertices", many)):
        print(f"    {label:40s} eta^2 mean={np.mean(v):.3f} min={np.min(v):.3f} max={np.max(v):.3f} ({DRAWS} draws)")
    print(f"    {'shells x log2-degree bins':40s} eta^2={joint:.3f}: shells add {joint - rows[-1][1]:+.3f} "
          f"to the degree, the degree adds {joint - rows[0][1]:+.3f} to the shells")
    sys.stdout.flush()


def main():
    rng = np.random.default_rng(SEED)
    for name in sys.argv[1:] or ["twitch"] + sorted(g for g in GRAPHS if g != "twitch"):
        analyze(name, rng)


if __name__ == "__main__":
    main()
