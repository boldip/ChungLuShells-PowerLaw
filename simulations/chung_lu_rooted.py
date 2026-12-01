#!/usr/bin/env python3


import argparse
import networkx as nx
import numpy as np
import math
import statistics
import time
from itertools import zip_longest
from scipy.special import zeta, gamma as Gamma
import random
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from utils import (MAXINT, plotDistr, degree, shells, mean_field_shell_sizes,
                estimate_harmonic, printef, print_dict)

SAMPLE_COLORS = [c for c in plt.rcParams['axes.prop_cycle'].by_key()['color']
                if matplotlib.colors.to_hex(c).lower() != '#d62728']          # drop the red of the default palette
MF_COLOR = 'black'
ROOTED_COLOR = 'red'

def build_parser():
    parser = argparse.ArgumentParser(description=__doc__,
                                    formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("n", type=int, nargs="?",
                        help="The number of nodes (power-law Chung-Lu mode)")
    parser.add_argument("gamma", type=float, nargs="?",
                        help="Exponent, float in (2,3) (power-law Chung-Lu mode)")
    parser.add_argument("--spec", type=str, metavar="EXPR",
                        help="Generic-graph mode, instead of n and gamma: a Python expression returning a networkx "
                            "graph, with $ replaced by the seed, e.g. \"nx.barabasi_albert_graph(20000, 2, seed=$)\". "
                            "The rooted prediction then uses the Chung-Lu model with the graphs' (averaged, sorted) "
                            "degree sequence as weights")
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
    # --- rooted exploration ------------------------------------------------
    parser.add_argument("--rooted", action="store_true",
                        help="Predict the harmonic-centrality distribution with the exploration rooted at each vertex (no graph needed)")
    parser.add_argument("--rooted-roots", type=int, default=100000, metavar="N",
                        help="Number of root vertices for the rooted prediction; all vertices if n <= N (default 100000)")
    parser.add_argument("--rooted-exact-gens", type=int, default=2, metavar="G",
                        help="Maximum number of layers sampled exactly before switching to mean field (default 2; 0 = pure mean field from the root)")
    parser.add_argument("--rooted-switch", type=float, default=1.0, metavar="F",
                        help="Switch to mean field earlier, as soon as the layer weight reaches F * S / w_max (default 1.0; 'inf' = never switch early)")
    parser.add_argument("--plot-rooted", action="store_true",
                        help="Also draw the rooted prediction as a red curve (requires --plot; implies --rooted)")
    parser.add_argument("--rooted-bins", type=str, default="same", metavar="SPEC",
                        help="Binned points of the rooted prediction drawn on top of its KDE (with --plot-rooted). "
                            "SPEC: 'same' = the bins of the sampled curves (default), an integer = that many "
                            "equal-width bins, a numpy rule (auto, fd, doane, scott, stone, rice, sturges, sqrt), "
                            "or 'none' = no points")
    parser.add_argument("--figsize", type=float, nargs=2, default=[12.0, 7.0], metavar=("WIDTH", "HEIGHT"),
                        help="Size of the saved figure in inches (default 12 7)")
    parser.add_argument("--dpi", type=int, default=150,
                        help="Resolution of the saved figure (default 150)")
    parser.add_argument("--sample-bins", type=str, default="match", metavar="SPEC",
                        help="Binned points of each sampled graph drawn on top of its curve (with --plot). "
                            "SPEC as for --rooted-bins, plus 'match' = use the same SPEC as --rooted-bins (default). "
                            "Rules and integers are computed once, from the first sample, so all samples share the bins")
    return parser


NUMPY_BIN_RULES = {"auto", "fd", "doane", "scott", "stone", "rice", "sturges", "sqrt"}

def valid_bins_spec(spec):
    """
        True if spec is 'none', 'same', a positive integer, or a numpy binning rule.
    """
    s = spec.strip().lower()
    if s in ("none", "same") or s in NUMPY_BIN_RULES:
        return True
    try:
        return int(s) > 0
    except ValueError:
        return False

def rooted_bin_edges(spec, values, plot_edges):
    """
        Bin edges for the binned points of the rooted prediction, restricted to
        the x-range of the plot. Returns None for 'none'.
    """
    s = spec.strip().lower()
    if s == "none":
        return None
    if s == "same":
        return np.asarray(plot_edges, dtype=float)
    bins = int(s) if s not in NUMPY_BIN_RULES else s
    return np.histogram_bin_edges(values, bins=bins, range=(plot_edges[0], plot_edges[-1]))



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

# ---------------------------------------------------------------------------
# Generic-graph mode (--spec)
# ---------------------------------------------------------------------------

def prepare_graph(G):
    """
        Simple undirected copy of G (no self-loops, no parallel edges), with the
        nodes relabeled 0..n-1 by decreasing degree, so that node 0 is the
        heaviest vertex and the main clique is a prefix {0, ..., k-1}.
    """
    if G.is_directed():
        G = G.to_undirected()
    G = nx.Graph(G) if G.is_multigraph() else G.copy()
    G.remove_edges_from(list(nx.selfloop_edges(G)))
    return nx.convert_node_labels_to_integers(G, ordering="decreasing degree")


def generate_spec_graphs(spec, sample, seed):
    """
        Evaluates the expression `spec` (with $ replaced by a seed) `sample`
        times and returns the prepared graphs and the seeds used. As in the
        generic script: with one sample and a given seed, that seed is used
        directly; otherwise the seeds are drawn from a generator seeded by `seed`.
    """
    if sample == 1 and seed is not None:
        seeds = [seed]
    else:
        rng = random.Random(seed)
        seeds = [rng.randint(0, 2**31 - 1) for _ in range(sample)]
    graphs = []
    for s in seeds:
        G = eval(spec.replace("$", str(s)), globals())
        if not isinstance(G, nx.Graph):
            raise ValueError(f"spec did not return a networkx graph, got {type(G)} instead")
        graphs.append(prepare_graph(G))
    return graphs, seeds


def weights_from_graphs(graphs):
    """
        Chung-Lu weights for a generic graph: the degree sequence sorted in
        non-increasing order, averaged position by position over the graphs.
    """
    seqs = [np.sort(np.array([d for _, d in G.degree()], dtype=float))[::-1] for G in graphs]
    n = max(len(s) for s in seqs)
    total, cnt = np.zeros(n), np.zeros(n)
    for s in seqs:
        total[:len(s)] += s
        cnt[:len(s)] += 1
    return total / cnt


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


# ---------------------------------------------------------------------------
# Rooted exploration: predicted distribution of the harmonic centrality
# ---------------------------------------------------------------------------

def weight_bins(w, n_top=64, n_log=128):
    """
        Group the vertices into weight classes, so that the cost of the rooted
        exploration does not depend on n.

        The n_top heaviest vertices get a class of their own (they are the
        hubs, where the cap min(1, w_i w_j / S) matters); the remaining
        vertices are grouped into n_log classes, equally spaced in log-weight
        (empty classes are dropped).

        Returns (counts, weights, bin_of_rank):
        counts[b]       number of vertices in class b
        weights[b]      mean weight of class b (so sum(counts * weights) = S)
        bin_of_rank[i]  class of the vertex of rank i
        Class 0 is always the heaviest vertex alone. Vertices of weight 0
        (isolated vertices of a generic graph) form one extra class of weight 0.
    """
    w = np.asarray(w, dtype=float)
    n = len(w)
    n_pos = int(np.count_nonzero(w > 0))   # w is non-increasing: zero weights come last
    n_top = max(1, min(n_top, n_pos))
    bin_of_rank = np.empty(n, dtype=np.int64)
    bin_of_rank[:n_top] = np.arange(n_top)
    counts = [np.ones(n_top)]
    sums = [np.array(w[:n_top], dtype=float)]
    n_classes = n_top
    if n_pos > n_top:
        logw = np.log(w[n_top:n_pos])
        edges = np.linspace(logw.min(), logw.max(), n_log + 1)
        idx = np.clip(np.digitize(logw, edges) - 1, 0, n_log - 1)
        c = np.bincount(idx, minlength=n_log)
        s = np.bincount(idx, weights=w[n_top:n_pos], minlength=n_log)
        keep = c > 0
        renum = np.cumsum(keep) - 1            # old class index -> new index
        bin_of_rank[n_top:n_pos] = n_top + renum[idx]
        counts.append(c[keep].astype(float))
        sums.append(s[keep])
        n_classes += int(keep.sum())
    zero_start = max(n_pos, n_top)
    if zero_start < n:                         # weight-0 vertices: one class of weight 0
        bin_of_rank[zero_start:] = n_classes
        counts.append(np.array([float(n - zero_start)]))
        sums.append(np.array([0.0]))
    counts = np.concatenate(counts)
    weights = np.concatenate(sums) / counts
    return counts, weights, bin_of_rank


def rooted_harmonic(params, roots, rng, exact_generations=2, switch_factor=1.0,
                    n_top=64, n_log=128, chunk=4096, r_max=100):
    """
        Predicted harmonic centrality of the vertices `roots` (given by rank),
        using the exploration rooted at each vertex:

            harm(v) = sum_{r >= 1} |L_v(r)| / r,   L_v(r) = {u : d(v, u) = r}.

        The layers are followed at the level of weight classes. Given the
        current layer, with k_b vertices in class b, an unreached vertex of
        class b' joins the next layer with probability

            1 - prod_b (1 - p_{b b'})^{k_b},    p_{b b'} = min(1, w_b w_b' / S).

        This is exact in the Chung-Lu model (the edges leaving the newest
        layer have not been examined yet), up to the grouping into classes.

        * While the layer is light, the next layer is SAMPLED (one Binomial
        per class). This is where the spread of harm(v) among vertices of
        the same weight comes from.
        * After `exact_generations` sampled layers, or as soon as the layer
        weight reaches switch_factor * S / w_max (the hubs are then reached
        almost surely), the root switches to MEAN FIELD: each new layer is
        replaced by its expectation.

        Each root gets its own independent exploration, which is fine because
        we only want the distribution of harm(v) over the vertices v.

        Returns (harm, in_giant): the predicted harmonic centrality of each
        root, and whether its exploration reached the heaviest vertex, i.e.
        whether the root is in the component of the main clique (the same set
        the sampled 'ball' contains).
    """
    S = params["S_exact"]
    counts, wb, bin_of_rank = weight_bins(params["w"], n_top, n_log)
    B = len(counts)
    P = np.minimum(1.0, np.outer(wb, wb) / S)
    L = np.log1p(-np.minimum(P, 1.0 - 1e-12))   # log(1 - p); finite even when p = 1
    threshold = switch_factor * S / params["w"][0]

    roots = np.asarray(roots)
    harm = np.zeros(len(roots))
    in_giant = np.zeros(len(roots), dtype=bool)
    for start in range(0, len(roots), chunk):
        rb = bin_of_rank[roots[start:start + chunk]]
        M = len(rb)
        rows = np.arange(M)
        reached = np.zeros((M, B))
        reached[rows, rb] = 1.0                 # the ball B_v(r), counts per class
        layer = np.zeros((M, B))
        layer[rows, rb] = 1.0                   # the layer L_v(r), counts per class
        h = np.zeros(M)
        mf = np.zeros(M, dtype=bool)            # root already switched to mean field
        alive = np.ones(M, dtype=bool)          # layer not empty
        for r in range(1, r_max + 1):
            W = layer @ wb                      # weight of the current layer
            mf |= alive & ((r - 1 >= exact_generations) | (W >= threshold))
            prob = -np.expm1(layer @ L)         # P[unreached vertex of class b' joins]
            np.clip(prob, 0.0, 1.0, out=prob)
            avail = np.maximum(counts[None, :] - reached, 0.0)
            new = avail * prob                  # mean-field (expected) next layer
            ex = alive & ~mf
            if ex.any():                        # sampled next layer
                new[ex] = rng.binomial(np.rint(avail[ex]).astype(np.int64), prob[ex])
            new[~alive] = 0.0
            reached += new
            layer = new
            size = new.sum(axis=1)
            h += size / r
            alive &= size > 1e-6
            if not alive.any():
                break
        harm[start:start + M] = h
        in_giant[start:start + M] = reached[:, 0] >= 0.5
    return harm, in_giant


def rooted_roots(n, how_many, rng):
    """
        Root vertices for the rooted prediction: every vertex if n <= how_many,
        otherwise how_many vertices drawn uniformly without replacement.
    """
    if how_many is None or how_many >= n:
        return np.arange(n)
    return rng.choice(n, size=how_many, replace=False)


def distribution_summary(vals):
    """
        One-line summary of a sample of harmonic-centrality values.
    """
    vals = np.asarray(vals, dtype=float)
    q = np.percentile(vals, [5, 25, 50, 75, 95])
    sd = vals.std(ddof=1) if len(vals) > 1 else 0.0
    return (f"mean {vals.mean():.2f} ± {sd:.2f} | q05 {q[0]:.1f}  q25 {q[1]:.1f}  "
            f"median {q[2]:.1f}  q75 {q[3]:.1f}  q95 {q[4]:.1f}  (N={len(vals)})")


def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)
    spec_mode = args.spec is not None
    if spec_mode:
        if args.n is not None or args.gamma is not None:
            parser.error("give either n and gamma, or --spec, not both")
        if args.sample is None:
            args.sample = 1                    # the graphs are needed to get the degree sequence
    elif args.n is None or args.gamma is None:
        parser.error("n and gamma are required unless --spec is given")
    if args.plot is not None and (not args.harmonic or args.sample is None):
        parser.error("--plot requires both --harmonic and --sample")
    if args.plot_mean_field and args.plot is None:
        parser.error("--plot-mean-field requires --plot")
    if args.area is not None and args.plot is None:
        parser.error("--area requires --plot")
    if args.plot_rooted and args.plot is None:
        parser.error("--plot-rooted requires --plot")
    if args.sample_bins.strip().lower() != "match" and not valid_bins_spec(args.sample_bins):
        parser.error(f"--sample-bins: invalid value '{args.sample_bins}' (use 'match', 'same', 'none', a positive "
                    f"integer, or one of {sorted(NUMPY_BIN_RULES)})")
    if not valid_bins_spec(args.rooted_bins):
        parser.error(f"--rooted-bins: invalid value '{args.rooted_bins}' (use 'same', 'none', a positive integer, "
                    f"or one of {sorted(NUMPY_BIN_RULES)})")

    # --- stub: real work goes here -------------------------------------
    timings = {}                                   # method -> seconds (summed over samples for MC)
    if spec_mode:
        # Generic graphs: generate them first, since the weights are their degree sequence
        t0 = time.perf_counter()
        try:
            spec_graphs, spec_seeds = generate_spec_graphs(args.spec, args.sample, args.seed)
        except Exception as e:
            print(f"Error evaluating spec: {e}")
            return
        timings["MC: graph generation"] = time.perf_counter() - t0
        w_spec = weights_from_graphs(spec_graphs)
        params = {"n": len(w_spec), "gamma": None, "w": w_spec, "S_exact": float(w_spec.sum())}
        spec_cliques = [main_clique_size(G) for G in spec_graphs]
        certified_clique = max(1, round(statistics.mean(spec_cliques)))
        print_dict({
            "spec": args.spec,
            "seeds": spec_seeds,
            "n": params["n"],
            "S (sum of degrees, averaged)": params["S_exact"],
            "max degree (averaged)": float(w_spec[0]),
            "main clique of the top-degree vertices (per sample)": spec_cliques,
        })
    else:
        params = all_params(args.n, args.gamma)
        print_dict(params)
        certified_clique = certified_clique_size(params)

    n = params["n"]
    gamma = params["gamma"]
    w = params["w"]
    if not spec_mode:
        t0 = time.perf_counter()
        asymp = asymptotic_shell_sizes(params)
        timings["asymptotic shell sizes"] = time.perf_counter() - t0
        print_dict({"shell_sizes (asymptotic)": asymp})
    t0 = time.perf_counter()
    mean_field = mean_field_shell_pl_sizes(params, certified_clique)
    timings["mean-field shell sizes"] = time.perf_counter() - t0
    print_dict({"shell_sizes (mean field)": mean_field})

    # --- rooted prediction (no graph needed) ----------------------------
    rooted_vals = None
    if args.rooted or args.plot_rooted:
        np_rng = np.random.default_rng(args.seed)
        roots = rooted_roots(n, args.rooted_roots, np_rng)
        t0 = time.perf_counter()
        harm_pred, giant_pred = rooted_harmonic(params, roots, np_rng,
                                                exact_generations=args.rooted_exact_gens,
                                                switch_factor=args.rooted_switch)
        elapsed = time.perf_counter() - t0
        timings["rooted prediction"] = elapsed
        rooted_vals = harm_pred[giant_pred]
        print_dict({
            "harmonic_centrality (rooted prediction, giant component)": distribution_summary(rooted_vals),
            "giant component fraction (rooted prediction)": f"{giant_pred.mean():.3f}",
            "rooted prediction time": f"{elapsed:.2f}s for {len(roots)} roots",
        })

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
                plot_colors = SAMPLE_COLORS
                # Binned points of the samples: spec, and edges computed once from the first sample
                sample_bins_spec = (args.rooted_bins if args.sample_bins.strip().lower() == "match"
                                    else args.sample_bins)
                sample_edges, sample_edges_ready = None, False
        for i in range(sample):
            if spec_mode:
                G = spec_graphs[i]                       # already generated (and timed)
                clique_size = spec_cliques[i]
            else:
                t0 = time.perf_counter()
                G = nx.expected_degree_graph(params["w"],   seed=rng.randint(0, 2**32 - 1))
                timings["MC: graph generation"] = timings.get("MC: graph generation", 0.0) + time.perf_counter() - t0
                clique_size = certified_clique
            deg = degree(G)
            dmax = max(deg)
            t0 = time.perf_counter()
            shells_list = shells(G, set(range(clique_size)))
            timings["MC: shells (BFS from clique)"] = timings.get("MC: shells (BFS from clique)", 0.0) + time.perf_counter() - t0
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
                t0 = time.perf_counter()
                harm_dict = nx.harmonic_centrality(G)
                timings["MC: harmonic centrality (all-pairs BFS)"] = timings.get("MC: harmonic centrality (all-pairs BFS)", 0.0) + time.perf_counter() - t0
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
                    # Binned points of this sample, in its own color, on top of its curve.
                    # Density = count / (vertices in the ball * bin width), same scale as the KDE.
                    if not sample_edges_ready:
                        sample_edges = rooted_bin_edges(sample_bins_spec, plot_first_vals, plot_edges)
                        sample_edges_ready = True
                    if sample_edges is not None and len(ball_harm) > 0:
                        counts_s, _ = np.histogram(ball_harm, bins=sample_edges)
                        dens_s = counts_s / (len(ball_harm) * np.diff(sample_edges))
                        centers_s = 0.5 * (sample_edges[:-1] + sample_edges[1:])
                        nz = counts_s > 0
                        plot_ax.plot(centers_s[nz], dens_s[nz], 'o', ms=3,
                                    color=plot_colors[i % len(plot_colors)])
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

            # Whole-distribution comparison: sampled (pooled over graphs) vs rooted prediction
            pooled = np.array([x for k in sorted(shell2harm) for x in shell2harm[k]], dtype=float)
            comparison = {
                "harmonic_centrality (sampled, giant component)": distribution_summary(pooled),
                "giant component fraction (sampled)": f"{ball_size_sampled / n:.3f}",
            }
            if rooted_vals is not None:
                from scipy.stats import ks_2samp
                comparison["KS distance (rooted prediction vs sampled)"] = f"{ks_2samp(rooted_vals, pooled).statistic:.3f}"
            print_dict(comparison)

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
                    plot_ax.plot(x, y, 'k--', color=MF_COLOR, label="Mean field")
                    plot_ax.legend()
                if args.plot_rooted and rooted_vals is not None and len(rooted_vals) > 1:
                    # Rooted prediction: KDE of the predicted values, with the same absolute
                    # bandwidth as the first sample's KDE so the curves are comparable.
                    h = math.sqrt(first_kde.covariance[0, 0])
                    sd = float(np.std(rooted_vals, ddof=1))
                    if sd > 0:
                        rooted_kde = gaussian_kde(rooted_vals, bw_method=h / sd)
                        x = np.linspace(plot_edges[0], plot_edges[-1], 400)
                        plot_ax.plot(x, rooted_kde(x), '--', color=ROOTED_COLOR, lw=2, label="Rooted prediction")
                    # Binned points on top of the KDE. Density = count / (all predicted
                    # values * bin width), so it is on the same scale as the KDE even when
                    # some values fall outside the plotted range.
                    edges_r = rooted_bin_edges(args.rooted_bins, rooted_vals, plot_edges)
                    if edges_r is not None:
                        counts_r, _ = np.histogram(rooted_vals, bins=edges_r)
                        dens_r = counts_r / (len(rooted_vals) * np.diff(edges_r))
                        centers_r = 0.5 * (edges_r[:-1] + edges_r[1:])
                        nz = counts_r > 0
                        plot_ax.plot(centers_r[nz], dens_r[nz], 'o', color=ROOTED_COLOR, ms=4,
                                    mfc='none', mew=1.2,
                                    label=f"Rooted prediction (binned, {len(edges_r) - 1} bins)")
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
                plot_ax.set_title(f"Harmonic centrality: {args.spec}" if spec_mode
                                else "Harmonic centrality: MC + MF lower bound")
                plot_fig.set_size_inches(*args.figsize)
                plot_fig.tight_layout()
                plot_fig.savefig(args.plot, dpi=args.dpi)
                print(f"Plot saved to {args.plot}")

    # --- timings ----------------------------------------------------------
    print("Timings (MC entries are summed over all sampled graphs):")
    for name, secs in timings.items():
        per = f"   ({secs / sample:.2f} s per graph)" if name.startswith("MC") and sample else ""
        print(f"  {name:<42} {secs:9.2f} s{per}")
    return

if __name__ == "__main__":
    main()

