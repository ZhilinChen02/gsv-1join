"""Shared helpers for the numerical checks.

Graphs are stored as adjacency bitmasks.  A test mu (a string over X/Y/Z, one letter
per qubit) accepts the graph-basis state |G_w> iff the syndrome w lies in the F_2
row space R_mu spanned by r_v(Z) = e_v, r_v(X) = A_v, r_v(Y) = A_v + e_v.
"""
import itertools

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

PARTNER = {'X': 'Z', 'Z': 'X', 'Y': 'Y'}


def adj_rows(n, edges):
    A = [0] * n
    for i, j in edges:
        A[i] |= 1 << j
        A[j] |= 1 << i
    return A


def row(A, v, b):
    """Row r_v(b) as a bitmask."""
    return {'Z': 1 << v, 'X': A[v], 'Y': A[v] ^ (1 << v)}[b]


def span(rows):
    """All elements of the F_2-span of the bitmask rows, and the rank."""
    basis = []
    for r in rows:
        x = r
        for b in basis:
            x = min(x, x ^ b)
        if x:
            basis.append(x)
    s = np.zeros(1, dtype=np.int64)
    for b in basis:
        s = np.concatenate([s, s ^ b])
    return s, len(basis)


def accept_matrix(n, edges, labels):
    """Rows: nonzero syndromes w; columns: tests mu in labels^n that do not accept
    every syndrome; entry 1 iff w is in R_mu."""
    A = adj_rows(n, edges)
    cols, keys = [], []
    for mu in itertools.product(labels, repeat=n):
        s, rk = span([row(A, v, mu[v]) for v in range(n)])
        if rk == n:          # accepts everything: never useful
            continue
        col = np.zeros(1 << n, dtype=np.int8)
        col[s] = 1
        cols.append(col[1:])
        keys.append(''.join(mu))
    return np.array(cols, dtype=np.float64).T, keys


def solve_beta(M):
    """Optimal beta = min_p max_{w != 0} acc_p(w), solved as an LP with HiGHS."""
    nw, m = M.shape
    A_ub = sp.hstack([sp.csr_matrix(M), -np.ones((nw, 1))], format='csr')
    c = np.zeros(m + 1)
    c[m] = 1
    A_eq = sp.csr_matrix(np.concatenate([np.ones(m), [0]])[None, :])
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(nw), A_eq=A_eq, b_eq=[1],
                  bounds=[(0, None)] * m + [(0, 1)], method='highs')
    return res.x[m], res.x[:m]


def max_acceptance(n, edges, protocol):
    """Exact max_{w != 0} acc_p(w) for a protocol {test string: Fraction}."""
    A = adj_rows(n, edges)
    acc = [0] * (1 << n)
    for mu, p in protocol.items():
        s, _ = span([row(A, v, mu[v]) for v in range(n)])
        for w in s.tolist():
            acc[w] += p
    assert sum(protocol.values()) == 1 and acc[0] == 1
    return max(acc[1:])


def local_complement(adj, v):
    nb = adj[v]
    out = list(adj)
    u = nb
    while u:
        low = u & (-u)
        i = low.bit_length() - 1
        out[i] ^= nb & ~low
        u ^= low
    return tuple(out)


def pivot(adj, u, v):
    return local_complement(local_complement(local_complement(adj, u), v), u)


def connected(adj, n):
    seen, stack = 1, [0]
    while stack:
        nb = adj[stack.pop()] & ~seen
        while nb:
            low = nb & (-nb)
            seen |= low
            stack.append(low.bit_length() - 1)
            nb ^= low
    return seen == (1 << n) - 1


def edges_of(adj, n):
    return [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]
