"""Loading of the real-world graphs used in the paper (see fetch.sh)."""

import os

import numpy as np
import pandas as pd
import scipy.sparse as sp

HERE = os.path.dirname(os.path.abspath(__file__))

# name -> raw file
GRAPHS = {f"as-{y}": f"{y}0101.as-rel.txt" for y in (2004, 2008, 2012, 2016, 2020, 2026)}
GRAPHS["twitch"] = "large_twitch_edges.csv"


def load(name):
    """Returns (ids, A): ids[i] is the original identifier (AS number, or
    Twitch numeric id) of vertex i, and A is the symmetric 0/1 adjacency
    matrix (CSR, no loops). Vertices are numbered by increasing identifier."""
    path = os.path.join(HERE, "raw", GRAPHS[name])
    if name == "twitch":
        e = pd.read_csv(path).values
    else:  # CAIDA serial-1: lines "AS1|AS2|relationship", comments start with '#'
        e = pd.read_csv(path, sep="|", comment="#", header=None, usecols=[0, 1]).values
    e = e[e[:, 0] != e[:, 1]]
    ids, idx = np.unique(e, return_inverse=True)
    idx = idx.reshape(e.shape)
    n = len(ids)
    A = sp.coo_matrix((np.ones(len(idx), dtype=np.float32), (idx[:, 0], idx[:, 1])), shape=(n, n))
    A = ((A + A.T) > 0).astype(np.float32).tocsr()
    return ids, A


def tier1(name):
    """The clique of tier-1 autonomous systems that CAIDA's inference
    algorithm starts from, as listed in the header of the raw file."""
    with open(os.path.join(HERE, "raw", GRAPHS[name])) as f:
        for line in f:
            if line.startswith("# input clique:") or line.startswith("# inferred clique:"):
                return np.array(line.split(":")[1].split(), dtype=np.int64)
            if not line.startswith("#"):
                break
    return None


def load_harmonic(name, ids):
    path = os.path.join(HERE, "harmonic", f"{name}.tsv")
    t = pd.read_csv(path, sep="\t", header=None)
    if not np.array_equal(t[0].values, ids):
        raise ValueError(f"{path} does not match the graph: rerun harmonic.py")
    return t[1].values.astype(float)


def as_names():
    """AS number -> "AS name (organization)", from the CAIDA AS Organizations file."""
    orgs, names = {}, {}
    section = None
    with open(os.path.join(HERE, "raw", "20260101.as-org2info.txt"), encoding="utf-8", errors="replace") as f:
        for line in f:
            if line.startswith("# format:"):
                section = "org" if line.startswith("# format:org_id") else "aut"
            elif not line.startswith("#"):
                t = line.rstrip("\n").split("|")
                if section == "org":
                    orgs[t[0]] = t[2]
                elif section == "aut":
                    names[int(t[0])] = (t[2], t[3])
    return {a: f"{n} ({orgs.get(o, '?')})" for a, (n, o) in names.items()}
