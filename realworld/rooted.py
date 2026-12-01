#!/usr/bin/env python3

"""
    The rooted exploration of the paper (Algorithm "rooted", implemented in
    ../simulations/chung_lu_rooted.py) applied to the real-world graphs:
    the degrees are taken as weights, the exploration is run from every
    vertex (or from 100000 uniformly random roots, for Twitch), and the
    predicted distribution of harmonic centrality over the giant component
    is compared with the exact one over the connected component of the
    greedy clique (as in shells.py).

    For each graph it prints the predicted and actual fraction of vertices
    in the giant component, mean and standard deviation of harmonic
    centrality, and the Kolmogorov-Smirnov distance between the two
    distributions. Parameters as in the paper: kappa = 1, G = 2,
    64 singleton classes and 128 logarithmic classes; fixed seed.
"""

import os
import sys

import numpy as np
from scipy.stats import ks_2samp

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "simulations"))

from chung_lu_rooted import rooted_harmonic, rooted_roots  # noqa: E402
from graphs import GRAPHS, load, load_harmonic  # noqa: E402
from shells import greedy_clique, shells  # noqa: E402

SEED = 20261201
ROOTS = 100000


def analyze(name):
    ids, A = load(name)
    h = load_harmonic(name, ids)
    deg = np.asarray(A.sum(1)).ravel().astype(float)
    ball = shells(A, greedy_clique(A, deg)) >= 0
    w = np.sort(deg)[::-1]
    params = {"n": len(w), "w": w, "S_exact": float(w.sum())}
    rng = np.random.default_rng(SEED)
    roots = rooted_roots(len(w), ROOTS, rng)
    pred, giant = rooted_harmonic(params, roots, rng)
    p, x = pred[giant], h[ball]
    print(f"{name}: giant predicted {giant.mean():.3f} actual {ball.mean():.3f}; "
          f"harmonic predicted {p.mean():.1f} ± {p.std():.1f}, actual {x.mean():.1f} ± {x.std():.1f}; "
          f"KS {ks_2samp(p, x).statistic:.3f}")
    sys.stdout.flush()


def main():
    for name in sys.argv[1:] or ["twitch"] + sorted(g for g in GRAPHS if g != "twitch"):
        analyze(name)


if __name__ == "__main__":
    main()
