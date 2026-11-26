#!/usr/bin/env python3

"""
    Exact harmonic centrality of the real-world graphs, by breadth-first
    visits from all the vertices (in batches, one process per core).
    Writes harmonic/NAME.tsv, one line "identifier<TAB>harmonic" per vertex.

    The precomputed files are part of the repository; this script is only
    needed to recompute them (minutes for the AS graphs; the Twitch graph
    takes about six core-hours).
"""

import argparse
import multiprocessing as mp
import os

import numpy as np

from graphs import GRAPHS, HERE, load

A = None


def visit(sources):
    """Harmonic centrality of the given sources: sum over k of (number of
    vertices at distance k) / k. The visits from all the sources proceed
    together, one bit per source: row v of F says from which sources v
    has just been reached."""
    n, B = A.shape[0], len(sources)
    F = np.zeros((n, (B + 63) // 64), dtype=np.uint64)
    j = np.arange(B)
    F[sources, j // 64] = np.uint64(1) << (j % 64).astype(np.uint64)  # The sources are distinct vertices
    seen = F.copy()
    h = np.zeros(B)
    k = 0
    while True:
        k += 1
        new = np.bitwise_or.reduceat(F[A.indices], A.indptr[:-1], axis=0) & ~seen  # No vertex is isolated
        count = np.unpackbits(new.view(np.uint8), axis=1, bitorder="little").sum(axis=0, dtype=np.int64)[:B]
        if not count.any():
            return h
        h += count / k
        seen |= new
        F = new


def main(argv=None):
    global A
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("names", nargs="*", default=list(GRAPHS), help="Graph names (default: all)")
    parser.add_argument("--batch", type=int, default=256, help="Sources visited together (default: 256)")
    parser.add_argument("--processes", type=int, default=os.cpu_count())
    args = parser.parse_args(argv)
    os.makedirs(os.path.join(HERE, "harmonic"), exist_ok=True)
    for name in args.names:
        ids, A = load(name)
        n = len(ids)
        batches = [np.arange(i, min(i + args.batch, n)) for i in range(0, n, args.batch)]
        with mp.get_context("fork").Pool(args.processes) as pool:  # Forked: the workers share A
            h = np.concatenate(pool.map(visit, batches, chunksize=1))
        with open(os.path.join(HERE, "harmonic", f"{name}.tsv"), "w") as f:
            for i, x in zip(ids, h):
                f.write(f"{i}\t{x:.6f}\n")
        print(f"{name}: n={n}, mean harmonic {h.mean():.1f}", flush=True)


if __name__ == "__main__":
    main()
