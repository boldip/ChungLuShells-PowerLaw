#!/usr/bin/env python3

"""
    Robustness checks for the AS graph (paragraph "Robustness" of the
    section "Experiments on real-world networks" of the paper).

    1. Measurement: the January 2026 snapshot without Hurricane Electric
       (AS6939, an open peering policy that inflates its degree), and the
       same snapshot as inferred by CAIDA's serial-2 dataset (which adds
       the multilateral peering links established through the route
       servers of Internet exchange points), with and without Hurricane
       Electric.
    2. Degree-preserving null model: for 2004 and 2026, two rewirings of
       the graph by double-edge swaps (keeping it simple; ten swap
       attempts per edge, of which five to seven succeed), i.e. the shells
       that the degrees alone would produce. Fixed random seed.

    For each graph it prints: number of vertices and edges, size N of the
    connected component of the greedy clique, degree assortativity r
    (Pearson) and rho (Spearman, more reliable for heavy tails),
    size of the greedy clique and how many of CAIDA's tier-1 ASes it
    contains, the mean-field coverage, eta^2, and for the first three
    shells the mean-field and actual size (as fractions of N), the
    certified lower bound and the minimum and mean harmonic centrality.

    Harmonic centralities of the modified graphs are recomputed exactly
    (a few minutes in all; the number of worker processes is
    min(#cores, 8), or the environment variable PROCESSES).
"""

import multiprocessing as mp
import os
import sys

import numpy as np
import pandas as pd
import scipy.sparse as sp
from scipy.stats import spearmanr

import graphs
import harmonic
from shells import greedy_clique, lower_bound, meanfield, shells

HE = 6939  # Hurricane Electric
PROCESSES = int(os.environ.get("PROCESSES", min(os.cpu_count(), 8)))  # each worker needs memory: lower if needed
SEED = 20261127
SERIAL2 = os.path.join(graphs.HERE, "raw", "20260101.as-rel2.txt")


def from_edges(e):
    """(ids, A) from an array of identifier pairs, as graphs.load does."""
    e = e[e[:, 0] != e[:, 1]]
    ids, idx = np.unique(e, return_inverse=True)
    idx = idx.reshape(e.shape)
    n = len(ids)
    A = sp.coo_matrix((np.ones(len(idx), dtype=np.float32), (idx[:, 0], idx[:, 1])), shape=(n, n))
    return ids, ((A + A.T) > 0).astype(np.float32).tocsr()


def edges_of(ids, A):
    U = sp.triu(A, 1).tocoo()
    return np.stack([ids[U.row], ids[U.col]], axis=1)


def without(ids, A, asn):
    e = edges_of(ids, A)
    return from_edges(e[(e[:, 0] != asn) & (e[:, 1] != asn)])


def rewire(A, rng, factor=10):
    """Degree-preserving double-edge swaps that keep the graph simple.
    Returns the new adjacency matrix and the number of swaps per edge."""
    U = sp.triu(A, 1).tocoo()
    E = np.stack([U.row, U.col], axis=1).astype(np.int64)
    n, m = A.shape[0], len(E)

    def key(a, b):
        return min(a, b) * n + max(a, b)

    present = set(int(key(a, b)) for a, b in E)
    tries = factor * m
    i1, i2, flip = rng.integers(0, m, tries), rng.integers(0, m, tries), rng.random(tries) < .5
    done = 0
    for t in range(tries):
        a, b = int(E[i1[t], 0]), int(E[i1[t], 1])
        c, d = int(E[i2[t], 0]), int(E[i2[t], 1])
        if flip[t]:
            c, d = d, c
        if len({a, b, c, d}) < 4:
            continue
        k1, k2 = key(a, d), key(c, b)
        if k1 in present or k2 in present:
            continue
        present -= {key(a, b), key(c, d)}
        present |= {k1, k2}
        E[i1[t]] = (a, d)
        E[i2[t]] = (c, b)
        done += 1
    B = sp.coo_matrix((np.ones(m, dtype=np.float32), (E[:, 0], E[:, 1])), shape=(n, n))
    return ((B + B.T) > 0).astype(np.float32).tocsr(), done / m


def harm(A):
    """Exact harmonic centralities (see harmonic.py)."""
    harmonic.A = A
    n = A.shape[0]
    batches = [np.arange(i, min(i + 256, n)) for i in range(0, n, 256)]
    with mp.get_context("fork").Pool(PROCESSES) as pool:  # Forked: the workers share A
        return np.concatenate(pool.map(harmonic.visit, batches, chunksize=1))


def assortativity(A):
    deg = np.asarray(A.sum(1)).ravel()
    U = sp.triu(A, 1).tocoo()
    x, y = deg[U.row], deg[U.col]
    return np.corrcoef(np.r_[x, y], np.r_[y, x])[0, 1], spearmanr(np.r_[x, y], np.r_[y, x]).statistic


def report(tag, ids, A, t1, h=None):
    deg = np.asarray(A.sum(1)).ravel().astype(float)
    if h is None:
        h = harm(A)
    C = greedy_clique(A, deg)
    d = shells(A, C)
    ball = d >= 0
    x, s, N = h[ball], d[ball], ball.sum()
    K = s.max() + 1
    act = np.bincount(s, minlength=K).astype(float)
    mf = meanfield(deg, C)
    L = max(K, len(mf))
    mf, act = np.pad(mf, (0, L - len(mf))), np.pad(act, (0, L - K))
    eta2 = 1 - sum(x[s == k].var() * (s == k).sum() for k in range(K)) / N / x.var()
    cert = lower_bound(act)
    print(f"{tag}: n={len(ids)} m={A.nnz // 2} N={N} r={assortativity(A)[0]:+.3f} rho={assortativity(A)[1]:+.3f} clique={len(C)} "
          f"tier-1 in clique={np.isin(t1, ids[C]).sum()}/{len(t1)} MF coverage={mf.sum() / N:.1%} eta^2={eta2:.3f}")
    for k in (1, 2, 3):
        y = x[s == k]
        print(f"    V({k}) MF={mf[k] / N:5.1%} actual={act[k] / N:5.1%} certified={cert[k]:.0f} "
              f"min={y.min():.0f} mean={y.mean():.0f}")
        if y.min() < cert[k] - 1e-6:
            raise AssertionError(f"{tag}: certified bound violated in shell {k}")
    sys.stdout.flush()


def main():
    rng = np.random.default_rng(SEED)
    print("== Degree-preserving null model")
    for name in ["as-2004", "as-2026"]:
        ids, A = graphs.load(name)
        t1 = graphs.tier1(name)
        report(f"{name}", ids, A, t1, graphs.load_harmonic(name, ids))
        for rep in range(2):
            R, swaps = rewire(A, rng)
            report(f"{name}, rewiring {rep + 1} ({swaps:.1f} swaps per edge)", ids, R, t1)
    print("== Measurement")
    t1 = graphs.tier1("as-2026")
    ids, A = graphs.load("as-2026")
    report("as-2026 without HE", *without(ids, A, HE), t1)
    ids, A = from_edges(pd.read_csv(SERIAL2, sep="|", comment="#", header=None, usecols=[0, 1]).values)
    report("as-2026 serial-2", ids, A, t1)
    report("as-2026 serial-2 without HE", *without(ids, A, HE), t1)


if __name__ == "__main__":
    main()
