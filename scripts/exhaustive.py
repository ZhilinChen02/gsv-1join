"""Exhaustive LP checks of the conjectures on small graphs.

  python exhaustive.py xz8     all 11,117 connected graphs on 8 vertices, X/Z measurements
  python exhaustive.py pauli8  all LC classes of connected 8-vertex graphs, X/Y/Z measurements
  python exhaustive.py xz9     all connected 9-vertex graphs up to pivoting, X/Z measurements

Pivoting on an edge uv corresponds to Hadamards on u, v up to Pauli corrections, so it
maps X/Z strategies to X/Z strategies; local complementation maps Pauli strategies to
Pauli strategies.  Hence one representative per class suffices.  Floating point LP (HiGHS).
"""
import pickle
import sys
import time

import pynauty
from networkx.generators.atlas import graph_atlas_g

from common import accept_matrix, connected, edges_of, local_complement, pivot, solve_beta


def cert(adj, n):
    g = pynauty.Graph(number_of_vertices=n, directed=False,
                      adjacency_dict={v: [u for u in range(n) if (adj[v] >> u) & 1] for v in range(n)})
    return pynauty.certificate(g)


def connected8():
    graphs = {}
    for G in graph_atlas_g():
        if G.number_of_nodes() != 7:
            continue
        adj = [0] * 8
        for i, j in G.edges():
            adj[i] |= 1 << j
            adj[j] |= 1 << i
        for nb in range(1 << 7):
            a = list(adj)
            a[7] = nb
            for u in range(7):
                if (nb >> u) & 1:
                    a[u] |= 1 << 7
            c = cert(a, 8)
            if c not in graphs:
                graphs[c] = tuple(a)
    return {c: a for c, a in graphs.items() if connected(a, 8)}


def connected9(conn8):
    # every connected graph has a vertex whose removal leaves it connected
    graphs = {}
    for a8 in conn8.values():
        for nb in range(1, 1 << 8):
            a = list(a8) + [nb]
            for u in range(8):
                if (nb >> u) & 1:
                    a[u] |= 1 << 8
            c = cert(a, 9)
            if c not in graphs:
                graphs[c] = tuple(a)
    return graphs


def classes(graphs, n, moves):
    parent = {c: c for c in graphs}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for c, a in graphs.items():
        for h in moves(a):
            ra, rb = find(c), find(cert(list(h), n))
            if ra != rb:
                parent[ra] = rb
    reps = {}
    for c in graphs:
        reps.setdefault(find(c), graphs[c])
    return reps


def run(reps, n, labels, target, what):
    t0, worst = time.time(), 0.0
    for a in reps.values():
        e = edges_of(a, n)
        beta, _ = solve_beta(accept_matrix(n, e, labels)[0])
        worst = max(worst, beta)
        if beta > target + 1e-7:
            print('VIOLATION', labels, e, beta, flush=True)
    print(f'{what}: max beta = {worst!r} (target {target:.6f}), {time.time() - t0:.1f} s', flush=True)


if __name__ == '__main__':
    mode = sys.argv[1]
    t0 = time.time()
    conn8 = connected8()
    print('connected graphs on 8 vertices:', len(conn8), flush=True)
    if mode == 'xz8':
        run(conn8, 8, 'XZ', 0.5, f'X/Z, all {len(conn8)} connected 8-vertex graphs')
    elif mode == 'pauli8':
        reps = classes(conn8, 8, lambda a: [local_complement(a, v) for v in range(8)])
        print('LC classes:', len(reps), flush=True)
        run(reps, 8, 'XYZ', 1 / 3, f'X/Y/Z, all {len(reps)} LC classes of connected 8-vertex graphs')
    elif mode == 'xz9':
        g9 = connected9(conn8)
        print('connected graphs on 9 vertices:', len(g9), flush=True)
        reps = classes(g9, 9, lambda a: [pivot(a, u, v) for u in range(9) for v in range(u + 1, 9) if (a[u] >> v) & 1])
        print('pivot classes:', len(reps), f'({time.time() - t0:.0f} s)', flush=True)
        run(reps, 9, 'XZ', 0.5, f'X/Z, all {len(reps)} pivot classes of connected 9-vertex graphs')
