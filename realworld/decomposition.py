#!/usr/bin/env python3

"""
    The decomposition of harmonic centrality quoted in the section on
    real-world networks. The harmonic centrality of v is
        harm(v) = n_1(v) + n_2(v)/2 + R(v),
    where n_d(v) is the number of vertices at distance d from v; the first
    two terms are a function of the degree and of the 2-hop reach, and R(v)
    collects the paths of length at least 3. For every graph it prints the
    share of the variance of harm carried by n_1 + n_2/2, the median share
    of harm(v) that they make up, and, on R, the fraction of variance
    explained by the shells, by the 2-hop reach in groups of the shell
    sizes, and by the linear fit on log 2-hop reach, and the mean of R in
    each shell.

    For the web graph the statistics are on the sample of webdomain.py
    (output/webdomain-sample.tsv), with the graph of raw/uk-2014-tpd.arcs.
    PROCESSES (environment variable) sets the number of worker processes.
"""

import os
import sys

import numpy as np

from baselines import eta2, r2, sizebins, two_hop
from graphs import GRAPHS, load, load_harmonic
from shells import greedy_clique, shells

HERE = os.path.dirname(os.path.abspath(__file__))


def report(name, h, s, deg, reach):
    n2 = reach - 1 - deg              # reach counts the vertex itself
    first = deg + n2 / 2
    R = h - first
    sizes = np.bincount(np.unique(s, return_inverse=True)[1])
    lr = np.log(reach)
    print(f"{name}: variance of harm explained by n1+n2/2 R^2={r2(h, [first]):.3f}; "
          f"median share of harm(v) in n1+n2/2 {np.median(first / h):.3f}")
    print(f"    on R (paths of length >= 3): shells eta^2={eta2(R, s):.3f}, "
          f"2-hop reach in groups of the shell sizes eta^2={eta2(R, sizebins(reach, sizes)):.3f}, "
          f"linear fit on log 2-hop reach R^2={r2(R, [lr]):.3f}")
    print("    mean of R by shell: " + ", ".join(f"V({k}) {R[s == k].mean():.0f}" for k in np.unique(s) if (s == k).sum() >= 40))
    sys.stdout.flush()


def main():
    for name in ["twitch"] + sorted(g for g in GRAPHS if g != "twitch"):
        ids, A = load(name)
        h = load_harmonic(name, ids)
        deg = np.asarray(A.sum(1)).ravel()
        d = shells(A, greedy_clique(A, deg))
        ball = d >= 0
        reach = two_hop(A)
        report(name, h[ball], d[ball], deg[ball], reach[ball])
    import webdomain as W
    A = W.load()
    A.setdiag(0)
    A.eliminate_zeros()
    z = np.loadtxt(os.path.join(HERE, "output", "webdomain-sample.tsv"))
    v, s, h = z[:, 0].astype(int), z[:, 1].astype(int), z[:, 2]
    deg = np.asarray(A.sum(1)).ravel()[v]
    B = A[v] @ A + A[v]
    B.data[:] = 1
    B.eliminate_zeros()
    report("uk-2014-tpd (sample)", h, s, deg, np.diff(B.indptr))


if __name__ == "__main__":
    main()
