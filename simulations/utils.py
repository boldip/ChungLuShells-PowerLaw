#!/usr/bin/env python3

"""
    Shared utilities: printing helpers, graph helpers (degree, shells),
    mean-field shell sizes, harmonic-centrality estimation and
    distribution plotting.
"""

import sys
import networkx as nx
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

MAXINT = sys.maxsize
UPTO = 10


def plotDistr(t, ax=None, kde=True, relative=True, bins=0, figsize=(7,4), color="red",
              distrname = None,
              label='Binned empirical probabilities',
              plotPoints=True):
    """
    Plots the empirical distribution of values in the given iterable t.

    Returns
    -------
    fig : matplotlib.figure.Figure
    ax  : matplotlib.axes.Axes
    """
    values = np.asarray(list(t))

    # Create figure/axes if not provided
    if ax is None:
        fig, ax = plt.subplots(figsize=figsize)
    else:
        fig = ax.figure

    if(np.isscalar(bins) and not bins):
        # Choose bins (Freedman–Diaconis)
        edges = np.histogram_bin_edges(values, bins='fd')
    else:
        edges = np.histogram_bin_edges(values, bins=bins)

    if(relative):
        # Density histogram (total area = 1, independent of bin width)
        hist, edges = np.histogram(values, bins=edges, density=True)
        centers = 0.5 * (edges[:-1] + edges[1:])
    else:
        hist, edges = np.histogram(values, bins=edges)
        centers = 0.5 * (edges[:-1] + edges[1:])

    if plotPoints:
        ax.plot(
            centers, hist, 'o', fillstyle='none',
            label=label,
            markersize=4, color=color
        )

    # KDE overlay (optional)
    try:
        if(kde):
            from scipy.stats import gaussian_kde
            kde = gaussian_kde(values.astype(float))
            x = np.linspace(edges[0], edges[-1], 400)
            y = kde(x)
            ax.plot(x, y, '-', label=None if plotPoints else label, color=color)
    except ImportError:
        pass

    ax.set_xlabel('Value')
    ax.set_ylabel('Density')

    if distrname is None:
        distrname = ""
    else:
        distrname += ": "
    ax.set_title(f"{distrname}Binned distribution + smooth curve")
    ax.grid(alpha=0.3)
    ax.legend()

    fig.tight_layout()
    return fig, ax

def degree(G):
    """
        Returns the degree of each node in G (0, 1, ...), counting self-loops only once.
    """
    n = G.number_of_nodes()
    deg_dict = dict(G.degree())
    deg = [deg_dict[i] for i in range(n)]
    for x in nx.nodes_with_selfloops(G):
       deg[x] -= 1
    return deg

def shells(G, X, how_many=MAXINT):
    """
        Returns the shells of G starting from X, up to how_many shells.
    """
    s = [set(X)]
    t = set(X)
    while len(s) < how_many:
        nbrs = set()
        for x in t:
            for v in G.neighbors(x):
                nbrs.add(v)
        nbrs -= t
        if len(nbrs) == 0:
            break
        s.append(nbrs)
        t |= nbrs
    return s

def mean_field_shell_sizes(w, main_clique_size, how_many=MAXINT):
    """
        Expected mean-field shell sizes for a Chung-Lu graph with the given
        weight vector w (non-increasing), starting from the main clique
        {0, ..., main_clique_size - 1}.
    """
    shell_sizes = [main_clique_size]

    w = np.asarray(w, dtype=float)
    S = float(w.sum())
    # Main clique
    inside = w[:main_clique_size]   # Weights inside the main clique
    outside = w[main_clique_size:]  # Weights outside the main clique (nodes implicitly renumbered 0..n-main_clique_size-1)

    # The full clique x rest matrix P[i,j] = min(w_i * w_j / S, 1) would take
    # main_clique_size * (n - main_clique_size) floats; instead accumulate
    # log(1 - P[i,j]) over the (few) clique nodes into one n-sized buffer,
    # reusing a single scratch buffer for all intermediate results.
    log_p_not = np.zeros_like(outside)
    tmp = np.empty_like(outside)
    with np.errstate(divide="ignore"):  # log1p(-1) = -inf is fine: it yields p = 1
        for wi in inside:
            np.multiply(outside, -wi / S, out=tmp)
            np.maximum(tmp, -1.0, out=tmp)  # tmp = -min(w_i * w_j / S, 1)
            np.log1p(tmp, out=tmp)
            log_p_not += tmp
    np.expm1(log_p_not, out=log_p_not)
    np.negative(log_p_not, out=log_p_not)
    p = log_p_not
        # p[j] = probability that j (outside of the main clique) is in the halo of the main clique
    shell_sizes.append(float(p.sum()))  # Expected size of shell 1
    already_in_ball = p.copy()
    while len(shell_sizes) < how_many:
        weight_last_shell = float(np.dot(outside, p))
            # Expected weight of the last shell
        np.multiply(outside, -weight_last_shell / S, out=tmp)
        np.expm1(tmp, out=tmp)
        np.negative(tmp, out=tmp)
            # tmp[v] = 1 - exp(-w_v * W_last_shell / S) = probability that v (outside of the ball) is connected to at least one node in the last shell
        np.subtract(1.0, already_in_ball, out=p)  # p (last shell) is no longer needed: reuse it
        p *= tmp
            # p[v] = probability that v (outside of the ball) is connected to at least one node in the last shell and is not already in the ball
        new_shell_size = float(p.sum())
        if new_shell_size < 1:
            break
        shell_sizes.append(new_shell_size)  # Expected size of the new shell
        already_in_ball += p
    return shell_sizes

def estimate_harmonic(shell_sizes, k):
    """
        Estimate the harmonic centrality of a node in shell k, given the expected shell sizes.
    """
    return sum([shell_sizes[j] / (k + 1 + j) for j in range(0, len(shell_sizes))])

def printef(what, value, dots=False):
    """
        Print a formatted line with the name of the parameter and its value, possibly followed by dots.
    """
    print(f"{what:40}= {value}", end="")
    if dots:
        print("...")
    else:
        print()

def print_dict(d):
    """
        Print a dictionary in a formatted way.
    """
    for k, v in d.items():
        if isinstance(v, np.ndarray):
            v = v[:UPTO + 1].tolist()  # keep one extra element so the "..." branch below triggers
        if isinstance(v, list):
            if len(v) > UPTO:
                printef(k, v[:UPTO] + ["..."])
            else:
                printef(k, v)
        else:
            printef(k, v)
