#!/usr/bin/env python3

"""
    Shell structure and harmonic centrality of the real-world graphs,
    compared with the Chung-Lu mean-field prediction (Algorithm
    "meanfield-shells" of the paper) fed with the graph's own degrees.

    For each graph the script computes the greedy clique among the
    vertices of largest degree (the central clique of the paper, built on
    the graph itself), the shells around it, the mean-field shell sizes
    seeded with the degrees of the clique vertices, and, for each shell,
    the lower bound of Theorem "harmonic-centrality" evaluated in two
    ways: at the actual shell sizes (a certified bound, which holds for
    every vertex of the shell) and at the mean-field shell sizes (an
    estimate of it computed from the degrees alone).

    Everything is computed on the connected component of the seed, of N
    vertices (the whole graph, except for 2 vertices of as-2008), and all
    percentages are fractions of N; the mean-field shells cover only a
    fraction of N ("MF coverage"). eta^2 is the correlation ratio of
    harmonic centrality on the shell index, i.e. the fraction of the
    variance of harmonic centrality explained by the shell index:
        eta^2 = 1 - sum_k |V(k)| Var(harmonic on V(k)) / (N Var(harmonic)).

    --seed caida seeds the shells with the clique of tier-1 ASes from
    which CAIDA's inference starts, instead of the greedy clique.
    --plot draws the harmonic histograms, stacked by shell (shells with
    at least 1% of the vertices), with dashed lines at the certified
    bounds and dotted lines at their mean-field estimates; --members lists
    who is in the clique and in each shell (with names, for the AS graphs).
"""

import argparse

import numpy as np

from graphs import GRAPHS, as_names, load, load_harmonic, tier1


def gamma_mle(deg):
    """Power-law exponent of the degree tail: continuous-approximation MLE,
    lower cutoff chosen by minimum Kolmogorov-Smirnov distance."""
    d = np.sort(deg[deg > 0]).astype(float)
    best = (np.inf, None, None)
    for xmin in np.unique(d):
        t = d[d >= xmin]
        if len(t) < 200:
            break
        g = 1 + len(t) / np.log(t / (xmin - 0.5)).sum()
        ks = np.abs(np.arange(len(t)) / len(t) - (1 - ((t - 0.5) / (xmin - 0.5)) ** (1 - g))).max()
        if ks < best[0]:
            best = (ks, g, xmin)
    return best[1], best[2]


def greedy_clique(A, deg, scan=3000):
    """Scans the vertices by decreasing degree (ties by index), keeping those adjacent to all kept so far."""
    clique = []
    for v in np.argsort(-deg, kind="stable")[:scan]:
        if np.isin(clique, A.indices[A.indptr[v]:A.indptr[v + 1]]).all():
            clique.append(v)
    return np.array(clique)


def shells(A, seed):
    """Distance of each vertex from the seed set (-1 if unreachable)."""
    n = A.shape[0]
    d = np.full(n, -1, dtype=np.int32)
    d[seed] = 0
    frontier = np.zeros(n, dtype=np.float32)
    frontier[seed] = 1
    k = 0
    while frontier.any():
        k += 1
        new = ((A @ frontier) > 0) & (d < 0)
        d[new] = k
        frontier = new.astype(np.float32)
    return d


def meanfield(w, seed):
    """Algorithm meanfield-shells, seeded with an arbitrary vertex set."""
    S = w.sum()
    inseed = np.zeros(len(w), dtype=bool)
    inseed[seed] = True
    r = w[~inseed]
    logq = np.zeros(len(r))
    with np.errstate(divide="ignore"):
        for wi in w[inseed]:
            logq += np.log1p(-np.minimum(1, wi * r / S))
    p = 1 - np.exp(logq)
    sigma = [inseed.sum(), p.sum()]
    b = p.copy()
    while True:
        W = (r * p).sum()
        p = (1 - b) * (1 - np.exp(-r * W / S))
        if p.sum() < 1:
            break
        sigma.append(p.sum())
        b += p
    return np.array(sigma, dtype=float)


def lower_bound(sizes):
    """Theorem harmonic-centrality: sum_i |V(i)| / (s + i + 1) - 1 / (2s + 1)."""
    D = len(sizes)
    return np.array([sum(sizes[i] / (s + i + 1) for i in range(D)) - 1 / (2 * s + 1) for s in range(D)])


def analyze(name, members=0, seed="greedy"):
    ids, A = load(name)
    h = load_harmonic(name, ids)
    n = len(ids)
    deg = np.asarray(A.sum(1)).ravel().astype(float)
    gamma, xmin = gamma_mle(deg)
    if seed == "caida":
        t1 = tier1(name)
        if t1 is None:
            raise ValueError(f"{name}: no CAIDA tier-1 clique")
        C = np.searchsorted(ids, t1)
    else:
        C = greedy_clique(A, deg)
    d = shells(A, C)
    ball = d >= 0
    x, s = h[ball], d[ball]
    N = ball.sum()
    K = s.max() + 1
    actual = np.bincount(s, minlength=K).astype(float)
    mf = meanfield(deg, C)
    L = max(K, len(mf))
    mf = np.pad(mf, (0, L - len(mf)))
    actual = np.pad(actual, (0, L - K))
    certified, estimate = lower_bound(actual), lower_bound(mf)
    within = sum(x[s == k].var() * (s == k).sum() for k in range(K)) / N
    eta2 = 1 - within / x.var()
    gap = max(abs(mf[k] - actual[k]) / N for k in (1, 2))
    print(f"{name} ({seed} seed): n={n} m={A.nnz // 2} component of the seed N={N} "
          f"gamma={gamma:.2f} (xmin={xmin:.0f}) clique={len(C)} "
          f"MF coverage={mf.sum() / N:.1%} degree-1={np.mean(deg == 1):.1%} eta^2={eta2:.3f} "
          f"max |MF-actual| on V(1),V(2)={gap:.1%}")
    print("  shell    MF%   actual%  MF estimate  certified   harmonic min   mean (sd)")
    for k in range(L):
        if k > 0 and max(actual[k], mf[k]) < 1e-3 * N:
            continue
        y = x[s == k]
        stats = f"{y.min():14.0f} {y.mean():7.0f} ({y.std():.0f})" if len(y) else "             -"
        print(f"  {k:5d} {mf[k] / N:6.1%} {actual[k] / N:8.1%} {estimate[k]:12.0f} {certified[k]:10.0f} {stats}")
        if len(y) and y.min() < certified[k] - 1e-6:
            raise AssertionError(f"{name}: certified bound violated in shell {k}")
    if members:
        names = as_names() if name.startswith("as-") else {}

        def show(v):
            return f"{ids[v]} {names.get(ids[v], '')} [degree {deg[v]:.0f}]"
        print(f"  clique, by degree:")
        for v in C[:members]:
            print("    " + show(v))
        for k in range(1, min(K, 5)):
            print(f"  shell {k}, largest degrees:")
            idx = np.where(d == k)[0]
            for v in idx[np.argsort(-deg[idx], kind="stable")[:members]]:
                print("    " + show(v))
        t1 = tier1(name)
        if t1 is not None:
            pos = d[np.searchsorted(ids, t1)]
            print(f"  CAIDA tier-1 clique ({len(t1)} ASes): shell of each = "
                  + " ".join(f"{a}:{p}" for a, p in zip(t1, pos)))
            print(f"  density of the tier-1 clique: "
                  f"{A[np.searchsorted(ids, t1)][:, np.searchsorted(ids, t1)].nnz / (len(t1) * (len(t1) - 1)):.3f}")
        # Spikes: vertices of degree 1 attached to the same neighbour share their harmonic centrality
        leaves = np.where(deg == 1)[0]
        _, counts = np.unique(A.indices[A.indptr[leaves]], return_counts=True)
        print(f"  largest groups of degree-1 vertices with a common neighbour: {np.sort(counts)[::-1][:5]}")
    return x, s, certified, estimate


TITLES = {"twitch": "Twitch gamers", **{f"as-{y}": f"AS graph, January {y}" for y in range(2004, 2027)}}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("names", nargs="*", default=list(GRAPHS), help="Graph names (default: all)")
    parser.add_argument("--members", type=int, default=0, metavar="N",
                        help="List the first N vertices of the clique and of each shell")
    parser.add_argument("--seed", choices=["greedy", "caida"], default="greedy",
                        help="Seed of the shells: greedy clique (default) or CAIDA's tier-1 clique")
    parser.add_argument("--plot", metavar="FILENAME",
                        help="Save the stacked histograms to this file (one panel per graph)")
    args = parser.parse_args(argv)
    results = [analyze(name, args.members, args.seed) for name in args.names]
    if args.plot is None:
        return
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 11})
    fig, axes = plt.subplots(1, len(results), figsize=(3.6 * len(results), 3.0), squeeze=False)
    for ax, name, (x, s, certified, estimate) in zip(axes[0], args.names, results):
        ks = [k for k in range(1, s.max() + 1) if (s == k).mean() >= 1e-2]
        lo = min(np.quantile(x, .002), estimate[ks[-1]] * 0.97)
        bins = np.linspace(lo, np.quantile(x, .999), 300) / 1e3
        colors = [f"C{k - 1}" for k in ks]
        ax.hist([x[s == k] / 1e3 for k in ks], bins=bins, stacked=True, color=colors,
                label=[f"$V({k})$" for k in ks])
        for k, c in zip(ks, colors):
            ax.axvline(certified[k] / 1e3, color=c, ls="--", lw=1.4)
            ax.axvline(estimate[k] / 1e3, color=c, ls=":", lw=1.4)
        ax.set_title(TITLES.get(name, name), fontsize=11)
        ax.set_xlabel("harmonic centrality (thousands)")
        ax.set_ylabel("vertices")
        ax.legend(fontsize=10, frameon=False)
    plt.tight_layout()
    plt.savefig(args.plot)


if __name__ == "__main__":
    main()
