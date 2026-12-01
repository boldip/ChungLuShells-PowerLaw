#!/usr/bin/env python3

"""
    The analysis of the section "Experiments on real-world networks" on a web
    graph: the graph of the top private domains of the 2014 crawl of the
    .uk web by the Laboratory for Web Algorithmics (uk-2014-tpd),
    symmetrized and without loops (the motivating graphs of the paper are
    directed web graphs; here the direction of the links is ignored).

    The graph is read from raw/uk-2014-tpd.arcs, one edge "x<TAB>y" per
    line (see the README for how to produce it from the LAW distribution);
    the graph is symmetrized and its loops are removed here. Exact harmonic centralities are computed
    for a uniform random sample of the vertices of the connected component
    of the greedy clique (breadth-first visits from the sampled vertices),
    and all the statistics that involve harmonic centrality are computed
    on the sample:

    - size, tail exponent, greedy clique, shell sizes, mean-field shells
      (Algorithm 1) and their coverage;
    - eta^2 of the shells and of the baselines of baselines.py (layers
      from the top-degree vertex and from the |C_n| top-degree vertices,
      degree, largest neighbour degree, 2-hop reach, random seeds), with
      as many equal-frequency groups as there are shells, and with groups
      of exactly the sizes of the shells; and R^2 of the linear fit of
      harmonic centrality on log 2-hop reach, without and with the shells;
    - the rooted prediction of Algorithm 2 against the sample;
    - the modes of the distribution, and its histogram stacked by shell.

    PROCESSES (environment variable) sets the number of worker processes.
"""

import multiprocessing as mp
import os
import sys

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import shortest_path
from scipy.stats import gaussian_kde, ks_2samp
from scipy.signal import find_peaks

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "simulations"))

from chung_lu_rooted import rooted_harmonic  # noqa: E402
from shells import gamma_mle, greedy_clique, meanfield, shells  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ARCS = os.path.join(HERE, "raw", "uk-2014-tpd.arcs")
SEED = 20261201
SAMPLE = 4000
DRAWS = 10
PROCESSES = int(os.environ.get("PROCESSES", min(os.cpu_count(), 8)))


def load():
    e = np.loadtxt(ARCS, dtype=np.int64)
    n = int(e.max()) + 1
    A = sp.coo_matrix((np.ones(len(e), dtype=np.float32), (e[:, 0], e[:, 1])), shape=(n, n))
    A = ((A + A.T) > 0).astype(np.float32).tocsr()
    A.setdiag(0)  # the public uk-2014-tpd-nat has loops; the paper's graph has none
    A.eliminate_zeros()
    return A


def _harm(rows):
    D = shortest_path(_A, unweighted=True, directed=False, indices=rows)
    with np.errstate(divide="ignore"):
        return np.where((D > 0) & np.isfinite(D), 1.0 / D, 0.0).sum(1)


def harmonic(A, roots, chunk=20):
    global _A
    _A = A
    parts = [roots[i:i + chunk] for i in range(0, len(roots), chunk)]
    with mp.get_context("fork").Pool(PROCESSES) as pool:
        return np.concatenate(pool.map(_harm, parts, chunksize=1))


def eta2(x, g):
    _, inv, cnt = np.unique(g, return_inverse=True, return_counts=True)
    s, s2 = np.bincount(inv, x), np.bincount(inv, x * x)
    return 1 - (s2 - s * s / cnt).sum() / (len(x) * x.var())


def eqbins(y, K):
    q = np.unique(np.quantile(y, np.linspace(0, 1, K + 1)[1:-1]))
    return np.searchsorted(q, y, side="right")


def sizebins(y, sizes):
    """Groups of the given sizes, assigned by decreasing y (the first, smallest group,
    like the clique V(0), gets the largest values)."""
    order = np.argsort(-y, kind="stable")
    g = np.empty(len(y), dtype=int)
    g[order] = np.repeat(np.arange(len(sizes)), sizes)
    return g


def r2(x, X):
    X = np.column_stack([np.ones(len(x))] + list(X))
    beta = np.linalg.lstsq(X, x, rcond=None)[0]
    return 1 - ((x - X @ beta) ** 2).sum() / ((x - x.mean()) ** 2).sum()


def main():
    rng = np.random.default_rng(SEED)
    A = load()
    n = A.shape[0]
    deg = np.asarray(A.sum(1)).ravel()
    gamma, xmin = gamma_mle(deg)
    C = greedy_clique(A, deg)
    d = shells(A, C)
    ball = np.flatnonzero(d >= 0)
    N = len(ball)
    K = d.max() + 1
    sizes = np.bincount(d[ball], minlength=K)
    mf = meanfield(deg.astype(float), C)
    print(f"uk-2014-tpd (symmetrized): n={n} m={A.nnz // 2} N={N} gamma={gamma:.2f} (xmin={xmin:.0f}) "
          f"clique={len(C)} degree-1={(deg == 1).mean():.1%} MF coverage={mf.sum() / N:.1%}")
    print("    shells (fraction): " + ", ".join(f"V({k}) {sizes[k] / N:.3f}" for k in range(K) if sizes[k] / N >= 0.001))
    print("    mean-field shells (fraction): " + ", ".join(f"V({k}) {mf[k] / N:.3f}" for k in range(len(mf)) if mf[k] / N >= 0.001))
    sys.stdout.flush()

    sample = np.sort(rng.choice(ball, SAMPLE, replace=False))
    h = harmonic(A, sample)
    s = d[sample]
    k = deg[sample]
    Ks = len(np.unique(s))
    top = shells(A, [int(np.argmax(deg))])[sample]
    topC = shells(A, np.argsort(-deg, kind="stable")[:len(C)])[sample]
    maxnb = np.array([deg[A.indices[A.indptr[v]:A.indptr[v + 1]]].max() for v in sample])
    B = A[sample] @ A + A[sample]
    B.data[:] = 1
    B.eliminate_zeros()
    reach = np.diff(B.indptr)
    shell_sizes = np.bincount(np.unique(s, return_inverse=True)[1])
    print(f"    sample of {SAMPLE} vertices of the component; harmonic centrality mean {h.mean():.0f} sd {h.std():.0f}")
    rows = [("shells (greedy clique)", s), ("layers from the top-degree vertex", top),
            (f"layers from the {len(C)} top-degree vertices", topC), ("degree, eq.-freq. bins", eqbins(k, Ks)),
            ("largest neighbour degree, eq.-freq. bins", eqbins(maxnb, Ks)), ("2-hop reach, eq.-freq. bins", eqbins(reach, Ks)),
            ("2-hop reach, groups of the shell sizes", sizebins(reach, shell_sizes))]
    for label, g in rows:
        print(f"    {label:45s} eta^2={eta2(h, g):.3f} ({len(np.unique(g))} groups)")
    rv = [eta2(h, shells(A, [rng.choice(ball)])[sample]) for _ in range(DRAWS)]
    rs = [eta2(h, shells(A, rng.choice(ball, len(C), replace=False))[sample]) for _ in range(DRAWS)]
    print(f"    {'layers from a random vertex':45s} eta^2 mean={np.mean(rv):.3f} min={np.min(rv):.3f} max={np.max(rv):.3f}")
    print(f"    {'layers from ' + str(len(C)) + ' random vertices':45s} eta^2 mean={np.mean(rs):.3f} min={np.min(rs):.3f} max={np.max(rs):.3f}")
    dummies = [(s == j).astype(float) for j in np.unique(s)[1:]]
    lr = np.log(reach)
    print(f"    linear fit on log 2-hop reach R^2={r2(h, [lr]):.3f}; with shell dummies R^2={r2(h, [lr] + dummies):.3f}")
    print(f"    modes of the distribution: {np.round(_modes(h)).astype(int).tolist()}")
    for j in np.unique(s):
        m = s == j
        if m.sum() >= 40:
            print(f"    V({j}): {m.sum()} sampled vertices, mean {h[m].mean():.0f} sd {h[m].std():.0f}")
    sys.stdout.flush()

    w = np.sort(deg.astype(float))[::-1]
    params = {"n": n, "w": w, "S_exact": float(w.sum())}
    roots = rng.choice(n, 100000, replace=False)
    pred, giant = rooted_harmonic(params, roots, rng)
    p = pred[giant]
    print(f"    rooted prediction: giant {giant.mean():.3f} (actual {N / n:.3f}); harmonic {p.mean():.0f} sd {p.std():.0f}; "
          f"KS against the sample {ks_2samp(p, h).statistic:.3f}")
    np.savetxt(os.path.join(HERE, "output", "webdomain-sample.tsv"), np.column_stack([sample, s, h]), fmt="%d\t%d\t%.6f",
               header="vertex\tshell\tharmonic")


def _modes(x):
    xs = np.linspace(np.quantile(x, .005), np.quantile(x, .995), 600)
    y = gaussian_kde(x)(xs)
    peaks, _ = find_peaks(y, prominence=0.05 * y.max())
    return xs[peaks]


if __name__ == "__main__":
    main()
