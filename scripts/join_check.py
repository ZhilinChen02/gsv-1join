"""Exact checks of the glued protocol of the main theorem.

(a) Random 1-joins of random small graphs, each side using an LP-optimal protocol
    rounded to exact rationals (pairs whose rounded protocol is not exactly optimal are skipped).
(b) Distance-hereditary graphs built from K2 by iterated 1-joins with the gadgets P3/K3.
"""
import random
import sys
from fractions import Fraction as F

import networkx as nx

from base_protocols import CASES
from common import PARTNER, accept_matrix, max_acceptance, solve_beta


def join(n1, e1, P1, m1, n2, e2, P2, m2, k):
    V1 = [x for x in range(n1) if x != m1]
    V2 = [y for y in range(n2) if y != m2]
    id1 = {x: i for i, x in enumerate(V1)}
    id2 = {y: len(V1) + i for i, y in enumerate(V2)}
    N1 = [b if a == m1 else a for a, b in e1 if m1 in (a, b)]
    N2 = [b if a == m2 else a for a, b in e2 if m2 in (a, b)]
    edges = ([(id1[a], id1[b]) for a, b in e1 if m1 not in (a, b)]
             + [(id2[a], id2[b]) for a, b in e2 if m2 not in (a, b)]
             + [(id1[x], id2[y]) for x in N1 for y in N2])
    prot = {}
    for mu1, p1 in P1.items():
        for mu2, p2 in P2.items():
            if PARTNER[mu1[m1]] != mu2[m2]:
                continue
            mu = ''.join(mu1[x] for x in V1) + ''.join(mu2[y] for y in V2)
            prot[mu] = prot.get(mu, 0) + k * p1 * p2
    return len(V1) + len(V2), edges, prot


def exact_optimal(n, edges, labels, target):
    M, keys = accept_matrix(n, edges, labels)
    _, p = solve_beta(M)
    prot = {k: F(float(x)).limit_denominator(4000) for k, x in zip(keys, p) if x > 1e-9}
    tot = sum(prot.values())
    if tot == 0:
        return None
    prot = {k: v / tot for k, v in prot.items()}
    return prot if max_acceptance(n, edges, prot) == target else None


def random_part(rng, k):
    while True:
        G = nx.gnp_random_graph(k, rng.uniform(0.3, 0.9), seed=rng.randint(0, 10 ** 9))
        N = [x for x in range(k) if rng.random() < 0.6]
        if not N:
            continue
        H = G.copy()
        H.add_node(k)
        H.add_edges_from((x, k) for x in N)
        if nx.is_connected(H):
            return list(H.edges())


def random_joins(labels, trials, nmax, seed):
    k = len(labels)
    target = F(1, k)
    rng = random.Random(seed)
    ok = bad = skipped = 0
    for _ in range(trials):
        n1, n2 = rng.randint(2, nmax), rng.randint(2, nmax)
        h1, h2 = random_part(rng, n1), random_part(rng, n2)
        P1 = exact_optimal(n1 + 1, h1, labels, target)
        P2 = exact_optimal(n2 + 1, h2, labels, target)
        if P1 is None or P2 is None:
            skipped += 1
            continue
        n, e, P = join(n1 + 1, h1, P1, n1, n2 + 1, h2, P2, n2, k)
        if sum(P.values()) != 1 or max_acceptance(n, e, P) != target:
            bad += 1
        else:
            ok += 1
    print(f'{labels}: random 1-joins: exactly optimal {ok}, failed {bad}, skipped {skipped}')
    assert bad == 0


def dh_graphs(labels, trials, nmax, seed):
    k = len(labels)
    target = F(1, k)
    lab = 'X/Z' if labels == 'XZ' else 'X/Y/Z'
    base = {name: (n, e, prot) for name, l, (n, e), prot, _ in CASES if l == lab}
    rng = random.Random(seed)
    cnt = nonbip = 0
    for _ in range(trials):
        n, e, P = base['K2']
        nfin = rng.randint(3, nmax)
        while n < nfin:
            u = rng.randrange(n)
            op = rng.choice(['pendant', 'false twin', 'true twin'])
            if op == 'pendant':
                n2, e2, P2 = base['P3']
                m2 = 0
            elif op == 'false twin':
                n2, e2, P2 = base['P3']
                m2 = 1
            else:
                n2, e2, P2 = base['K3']
                m2 = 0
            n, e, P = join(n, e, P, u, n2, e2, P2, m2, k)
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from(e)
        assert nx.is_connected(G)
        assert max_acceptance(n, e, P) == target, (labels, n, e)
        cnt += 1
        nonbip += not nx.is_bipartite(G)
    print(f'{labels}: {cnt} distance-hereditary graphs (up to {nmax} vertices, {nonbip} non-bipartite) '
          f'from iterated 1-joins: max acceptance exactly {target}')


if __name__ == '__main__':
    quick = '--quick' in sys.argv
    dh_graphs('XZ', 30 if quick else 150, 11, 42)
    dh_graphs('XYZ', 30 if quick else 150, 9, 42)
    random_joins('XZ', 60 if quick else 300, 5, 11)
    random_joins('XYZ', 20 if quick else 60, 4, 12)
