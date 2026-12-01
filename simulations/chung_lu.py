#!/usr/bin/env python3

import argparse
import networkx as nx
import numpy as np
import math
import statistics
from itertools import zip_longest
from scipy.special import zeta, gamma as Gamma
import random
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from utils import (MAXINT, plotDistr, degree, shells, mean_field_shell_sizes,
                   estimate_harmonic, printef, print_dict)


def build_parser():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("n", type=int,
                        help="The number of nodes")
    parser.add_argument("gamma", type=float,
                        help="Exponent, float in (2,3)")
    parser.add_argument("--sample", type=int,
                        help="Number of sample graphs to generate")
    parser.add_argument("--seed", type=int,
                        help="Seed used to generate graphs")
    parser.add_argument("--harmonic", action="store_true",
                        help="Compute harmonic centrality")
    parser.add_argument("--plot", type=str, metavar="FILENAME",
                        help="Save overlapped harmonic-centrality distribution plots to this PNG file (requires --harmonic and --sample)")
    parser.add_argument("--plot-mean-field", action="store_true",
                        help="Also draw the mean-field predicted density as a black dashed curve (requires --plot)")
    parser.add_argument("--area", type=int, metavar="NUMBER",
                        help="Highlight the NUMBER shells with the largest sampled fractions as colored areas under the curve, each spanning mean ± one stdev (requires --plot)")
    return parser



def main_clique_size(G):
    """
        Returns the size of the main clique in G.
    """
    n = G.number_of_nodes()
    for k in range(n):
        for j in range(k):
            if not G.has_edge(j, k):
                return k
    return n

def all_params(n, gamma):
    """
        Returns a dictionary with all the parameters of the model, given n and gamma.
    """
    alpha = n * (gamma - 1)
    delta = gamma - 2
    dmax = ((gamma - 1) / alpha) ** (1 / (1-gamma))
    w = np.arange(1, n + 1, dtype=float)
    np.power(w, 1 / (1 - gamma), out=w)
    w *= dmax
    S = (gamma - 1) / (gamma - 2) * n
    m = S / 2
    return {
        "n": n,
        "gamma": gamma,
        "alpha": alpha,
        "delta": delta,
        "dmax": dmax,
        "w": w,
        "S_asymp": S,
        "S_exact": float(w.sum())
    }

def asymptotic_shell_sizes(params, how_many=MAXINT):
    """
        Expected asymptotic main shell sizes.
    """
    w = params["w"]
    gamma = params["gamma"]
    delta = params["delta"]
    S = params["S_asymp"]
    n = params["n"]
    shell_sizes = []
    main_clique_size = ((gamma - 2) / (gamma - 1)) ** ((gamma - 1) / 2) * n ** ((3 - gamma) / 2)
    shell_sizes.append(main_clique_size)
    total = main_clique_size
    for k in range(0, how_many):
        t = Gamma(3 - gamma) ** ((1 - delta ** k) / (1 - delta)) * S ** (1 - (delta ** (k + 1)) / 2)
        t = min(t, n - total)
        shell_sizes.append(float(t))
        total += t
        if total >= n:
            break
    return shell_sizes

def mean_field_shell_pl_sizes(params, main_clique_size, how_many=MAXINT):
    """
        Expected mean-field shell sizes for the power-law model: computes the
        weight vector w from params and delegates to mean_field_shell_sizes.
    """
    return mean_field_shell_sizes(params["w"], main_clique_size, how_many)

def certified_clique_size(params):
    """
        Size t of the largest prefix {0, ..., t-1} of w that is a *certified*
        clique: every pair i < j < t has w[i]*w[j] >= S, so p_ij = 1 and the
        edges are present deterministically in every sampled graph.

        Since w is sorted in non-increasing order, the binding constraint for
        the prefix of size t is its two smallest weights, w[t-2]*w[t-1] >= S;
        we grow t while adding node t keeps the property, i.e. while
        w[t]*w[t-1] >= S.
    """
    w = params["w"]
    S = params["S_exact"]
    t = 1                                  # {0} alone is trivially a clique
    while t < len(w) and w[t] * w[t - 1] >= S:
        t += 1
    return t

def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.plot is not None and (not args.harmonic or args.sample is None):
        parser.error("--plot requires both --harmonic and --sample")
    if args.plot_mean_field and args.plot is None:
        parser.error("--plot-mean-field requires --plot")
    if args.area is not None and args.plot is None:
        parser.error("--area requires --plot")

    # --- stub: real work goes here -------------------------------------
    params = all_params(args.n, args.gamma)
    print_dict(params)
    certified_clique = certified_clique_size(params)

    n = params["n"]
    gamma = params["gamma"]
    w = params["w"]
    asymp = asymptotic_shell_sizes(params)
    print_dict({"shell_sizes (asymptotic)": asymp})
    mean_field = mean_field_shell_pl_sizes(params, certified_clique)
    print_dict({"shell_sizes (mean field)": mean_field})

    sample = args.sample
    if sample is not None:
        print(f"Sampling {sample} graphs...")
        rng = random.Random(args.seed)
        shell_sizes_samples = []
        if args.harmonic:
            shell2harm = {}
            if args.plot is not None:
                plot_fig, plot_ax = None, None
                plot_edges = None  # Common bin edges (from the first sample) so curves are comparable
                plot_first_vals = None  # First sample's values, kept to match the KDE bandwidth for the MF curve
                plot_colors = plt.rcParams['axes.prop_cycle'].by_key()['color']
        for i in range(sample):
            G = nx.expected_degree_graph(params["w"],   seed=rng.randint(0, 2**32 - 1))
            deg = degree(G)
            dmax = max(deg)
            clique_size = certified_clique
            shells_list = shells(G, set(range(clique_size)))
            shell_sizes = [len(shell) for shell in shells_list]
            # Add the shell sizes to the samples (creating new shell size samples, if needed)
            for j in range(len(shell_sizes)):
                if len(shell_sizes_samples) <= j:
                    shell_sizes_samples.append([0] * i)  # Fill with zeros for previous samples
                shell_sizes_samples[j].append(shell_sizes[j])
            # Add a 0 to the samples for shells that are not present in this graph
            for j in range(len(shell_sizes), len(shell_sizes_samples)):
                shell_sizes_samples[j].append(0)
            # Harmonic, if requested
            if args.harmonic:
                harm_dict = nx.harmonic_centrality(G)
                if args.plot is not None:
                    # Only plot the vertices in the ball around the main clique (the giant component)
                    ball_harm = [harm_dict[x] for shell in shells_list for x in shell]
                    if plot_edges is None:
                        plot_first_vals = np.asarray(ball_harm, dtype=float)
                        plot_edges = np.histogram_bin_edges(plot_first_vals, bins='fd')
                    plot_fig, plot_ax = plotDistr(ball_harm, ax=plot_ax, bins=plot_edges,
                                                  color=plot_colors[i % len(plot_colors)],
                                                  label=f"Sample {i}", distrname="Harmonic",
                                                  plotPoints=False)
                for k in range(len(shells_list)):
                    for x in shells_list[k]:
                        if k not in shell2harm:
                            shell2harm[k] = []
                        shell2harm[k].append(harm_dict[x])

        # Compute the mean and standard deviation of the shell sizes across the samples
        means = [statistics.mean(sizes) for sizes in shell_sizes_samples]
        stds = [statistics.stdev(sizes) if len(sizes) > 1 else 0 for sizes in shell_sizes_samples]
        print_dict({"shell_sizes (sampled)": [f"{mean:.2f} ± {std:.2f}" for mean, std in zip(means, stds)]})

    if args.harmonic:
        n_shells = len(mean_field)
        ball_size_mf = sum(mean_field)
        estimated_harmonic = [(estimate_harmonic(mean_field, k), mean_field[k] / ball_size_mf) for k in range(n_shells)]
        print_dict({"harmonic_centrality (MF estimation)": estimated_harmonic})
        if sample is not None:
            ball_size_sampled = sum(means)
            computed_harmonic = [(statistics.mean(shell2harm[k]),statistics.stdev(shell2harm[k])) if len(shell2harm[k]) > 1 else (statistics.mean(shell2harm[k]),0) for k in sorted(shell2harm.keys())]
            print_dict({"harmonic_centrality (sampled)": [f"({ms[0]:.2f} ± {ms[1]:.2f}, {means[i] / ball_size_sampled:.2f})" for i, ms in enumerate(computed_harmonic)]})
            if args.plot is not None:
                from scipy.stats import gaussian_kde
                first_kde = gaussian_kde(plot_first_vals)
                if args.plot_mean_field:
                    # Mean-field predicted density: one Gaussian per shell, centered at its
                    # estimated harmonic value, with variance = (sampled within-shell std)^2
                    # + KDE bandwidth^2 so it is comparable to the KDE-smoothed sample curves.
                    bw2 = first_kde.covariance[0, 0]
                    mf_p = np.asarray(mean_field) / sum(mean_field)
                    mf_h = [estimate_harmonic(mean_field, k) for k in range(len(mean_field))]
                    mf_var = [bw2 + (statistics.stdev(shell2harm[k]) ** 2
                                     if k in shell2harm and len(shell2harm[k]) > 1 else 0)
                              for k in range(len(mean_field))]
                    x = np.linspace(plot_edges[0], plot_edges[-1], 400)
                    y = sum(pk * np.exp(-(x - hk)**2 / (2 * vk)) / math.sqrt(2 * math.pi * vk)
                            for hk, pk, vk in zip(mf_h, mf_p, mf_var))
                    plot_ax.plot(x, y, 'k--', label="Mean field")
                    plot_ax.legend()
                if args.area is not None:
                    # Highlight the shells with the largest sampled fractions as
                    # translucent areas under the first sample's KDE, spanning mean ± std;
                    # alpha blending mixes the colors where areas overlap.
                    fracs = [means[i] / ball_size_sampled for i in range(len(computed_harmonic))]
                    top = sorted(range(len(computed_harmonic)), key=fracs.__getitem__, reverse=True)[:args.area]
                    for j, k in enumerate(top):
                        m, s = computed_harmonic[k]
                        xs = np.linspace(m - s, m + s, 200)
                        plot_ax.fill_between(xs, 0.0, first_kde(xs), alpha=0.4,
                                             color=plot_colors[(sample + j) % len(plot_colors)],
                                             label=f"Shell {k} (±1σ)")
                    plot_ax.legend()
                plot_ax.set_title("Harmonic centrality: MC + MF lower bound")
                plot_fig.savefig(args.plot, dpi=150)
                print(f"Plot saved to {args.plot}")
    return

if __name__ == "__main__":
    main()
