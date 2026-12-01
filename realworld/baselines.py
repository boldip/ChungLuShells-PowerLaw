#!/usr/bin/env python3

"""
    Baselines for eta^2 (paragraph "Baselines" of the subsection "Two
    real-world networks" of the paper).

    eta^2 is the fraction of the variance of harmonic centrality explained
    by a grouping of the vertices (the correlation ratio), computed, as in
    shells.py, on the connected component of the greedy clique. For each
    graph the script compares the shells around the greedy clique with:
    the shells around CAIDA's tier-1 clique (AS graphs only); the distance
    layers from the vertex of largest degree; the distance layers from
    the |C_n| vertices of largest degree (without the clique constraint);
    the degree, binned into as many equal-frequency bins as there are
    shells, and binned by floor(log2(degree)); the access to hubs, i.e.
    the largest degree of a neighbour and the sum of the degrees of the
    neighbours (an upper bound on the number of vertices at distance at
    most 2), and the exact number of vertices at distance at most 2, binned into as many equal-frequency bins as there are
    shells; the k-core index (one group per core number); the distance
    layers from a uniformly random vertex of the component, and from as
    many random vertices as the clique has (ten draws each, with a seed
    that depends only on SEED and on the graph, so that the results do not
    depend on which graphs are analyzed). Finally, it gives eta^2 of the
    joint grouping (shell, log2-degree bin), which says how much the shells
    add to the degree and vice versa.
"""

import multiprocessing as mp
import os
import sys
import zlib

import networkx as nx

import numpy as np

from graphs import GRAPHS, load, load_harmonic, tier1
from shells import greedy_clique, shells

SEED = 20261201
PROCESSES = int(os.environ.get("PROCESSES", min(os.cpu_count(), 8)))
DRAWS = 10


def _reach(rows):
    B = _A[rows] @ _A + _A[rows]
    B.data[:] = 1
    B.eliminate_zeros()
    return np.diff(B.indptr)  # |B_2(v)|, counting v itself (via A^2): an offset that does not affect the bins


def two_hop(A, chunk=200):
    """Number of vertices at distance at most 2 from each vertex."""
    global _A
    _A = A
    parts = [np.arange(i, min(i + chunk, A.shape[0])) for i in range(0, A.shape[0], chunk)]
    with mp.get_context("fork").Pool(PROCESSES) as pool:  # Forked: the workers share A
        return np.concatenate(pool.map(_reach, parts, chunksize=1))


def sizebins(y, sizes):
    """Groups of the given sizes, assigned by decreasing y (the first, smallest group,
    like the clique V(0), gets the largest values)."""
    order = np.argsort(-y, kind="stable")
    g = np.empty(len(y), dtype=int)
    g[order] = np.repeat(np.arange(len(sizes)), sizes)
    return g


def r2(x, cols):
    X = np.column_stack([np.ones(len(x))] + list(cols))
    beta = np.linalg.lstsq(X, x, rcond=None)[0]
    return 1 - ((x - X @ beta) ** 2).sum() / ((x - x.mean()) ** 2).sum()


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
    top = shells(A, np.argsort(-deg, kind="stable")[:len(C)])[ball]
    rows.append((f"layers from the {len(C)} top-degree vertices", eta2(x, top), groups(top)))

    def eqbins_k(y, K):
        q = np.unique(np.quantile(y, np.linspace(0, 1, K + 1)[1:-1]))
        return np.searchsorted(q, y, side="right")

    def eqbins(y):
        return eqbins_k(y, groups(s))

    qb = eqbins(k)
    rows.append(("degree, equal-frequency bins", eta2(x, qb), groups(qb)))
    maxnb = np.array([deg[A.indices[A.indptr[v]:A.indptr[v + 1]]].max() for v in range(len(deg))])[ball]
    sumnb = np.asarray(A @ deg).ravel()[ball]
    reach = two_hop(A)[ball]
    for label, y in (("largest neighbour degree, eq.-freq. bins", maxnb), ("sum of neighbour degrees, eq.-freq. bins", sumnb), ("2-hop reach, eq.-freq. bins", reach)):
        b = eqbins(y)
        rows.append((label, eta2(x, b), groups(b)))
    core = np.array(list(nx.core_number(nx.from_scipy_sparse_array(A)).values()))[ball]
    rows.append(("k-core index", eta2(x, core), groups(core)))
    rows.append(("degree, log2 bins", eta2(x, l2), groups(l2)))
    pool = np.flatnonzero(ball)
    one = [eta2(x, shells(A, [rng.choice(pool)])[ball]) for _ in range(DRAWS)]
    many = [eta2(x, shells(A, rng.choice(pool, len(C), replace=False))[ball]) for _ in range(DRAWS)]
    big = sum(1 for k in np.unique(s) if (s == k).mean() >= 0.01)
    r3, r10 = eqbins_k(reach, big), eqbins_k(reach, 10)
    rj = eta2(x, s * 100 + r10)
    within = {k: np.corrcoef(x[s == k], np.log(reach[s == k]))[0, 1] for k in (1, 2) if (s == k).sum() > 100}
    joint = eta2(x, s * 1000 + l2)
    print(f"{name}: N={ball.sum()} clique={len(C)}")
    for label, e, g in rows:
        print(f"    {label:40s} eta^2={e:.3f} ({g} groups)")
    for label, v in (("layers from a random vertex", one), (f"layers from {len(C)} random vertices", many)):
        print(f"    {label:40s} eta^2 mean={np.mean(v):.3f} min={np.min(v):.3f} max={np.max(v):.3f} ({DRAWS} draws)")
    print(f"    {'2-hop reach, ' + str(big) + ' eq.-freq. bins':40s} eta^2={eta2(x, r3):.3f} ({big} = number of shells with at least 1% of the vertices)")
    print(f"    {'2-hop reach, 10 eq.-freq. bins':40s} eta^2={eta2(x, r10):.3f}; with the shells {rj:.3f}: shells add {rj - eta2(x, r10):+.3f} "
          f"to the 2-hop reach, the 2-hop reach adds {rj - rows[0][1]:+.3f} to the shells")
    sizes = np.bincount(np.unique(s, return_inverse=True)[1])
    print(f"    {'2-hop reach, groups of the shell sizes':40s} eta^2={eta2(x, sizebins(reach, sizes)):.3f} (shells {rows[0][1]:.3f})")
    dummies = [(s == j).astype(float) for j in np.unique(s)[1:]]
    print(f"    linear fit on log(2-hop reach) R^2={r2(x, [np.log(reach)]):.3f}; "
          f"with shell indicators R^2={r2(x, [np.log(reach)] + dummies):.3f}")
    print("    correlation of harmonic centrality with log(2-hop reach) within " +
          ", ".join(f"V({k}): {c:.3f}" for k, c in within.items()))
    print(f"    {'shells x log2-degree bins':40s} eta^2={joint:.3f}: shells add {joint - rows[-1][1]:+.3f} "
          f"to the degree, the degree adds {joint - rows[0][1]:+.3f} to the shells")
    sys.stdout.flush()


def main():
    for name in sys.argv[1:] or ["twitch"] + sorted(g for g in GRAPHS if g != "twitch"):
        analyze(name, np.random.default_rng([SEED, zlib.crc32(name.encode())]))


if __name__ == "__main__":
    main()
