"""Inequality on K4 (Lemma 8 in the paper): exact vertex enumeration and LP certificates.

Side 1 variables (x0,x1,z0,z1,y0,y1) satisfy (T) and (B); side 2 satisfies (T) only.
F = x0 Z0 + x1 Z1 + z0 X0 + z1 X1 + y0 Y0 + y1 Y1 <= 1.
"""
import itertools
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import linprog


def tri_rows():
    R = []
    for a in (0, 1):
        for c in (0, 1):
            v = [0] * 6
            v[a] = 1
            v[2 + c] = 1
            v[4 + (a + c) % 2] = 1
            R.append(v)
    return R


BLOCK = [[1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1]]


def vertices(rows):
    cons = [(r, Fr(1)) for r in rows] + [([-1 if j == i else 0 for j in range(6)], Fr(0)) for i in range(6)]
    out = set()
    for S in itertools.combinations(range(len(cons)), 6):
        M = [[Fr(x) for x in cons[i][0]] + [cons[i][1]] for i in S]
        ok = True
        for col in range(6):
            piv = next((r for r in range(col, 6) if M[r][col] != 0), None)
            if piv is None:
                ok = False
                break
            M[col], M[piv] = M[piv], M[col]
            for r in range(6):
                if r != col and M[r][col] != 0:
                    f = M[r][col] / M[col][col]
                    M[r] = [a - f * b for a, b in zip(M[r], M[col])]
        if not ok:
            continue
        x = tuple(M[i][6] / M[i][i] for i in range(6))
        if all(sum(Fr(a) * b for a, b in zip(r, x)) <= rhs for r, rhs in cons):
            out.add(x)
    return sorted(out)


def F(p, q):
    return p[0] * q[2] + p[1] * q[3] + p[2] * q[0] + p[3] * q[1] + p[4] * q[4] + p[5] * q[5]


if __name__ == '__main__':
    P = vertices(tri_rows() + BLOCK)
    Q = vertices(tri_rows())
    print('vertices: side 1 (T)+(B):', len(P), ' side 2 (T) only:', len(Q))
    print('max F over all vertex pairs =', max(F(p, q) for p in P for q in Q))
    # degree-(1,1) certificates per ordering case, as used by `linarith` in GSV.lean
    pg = {'x0': {'x0': 1}, 'x1': {'x1': 1}, 'z0': {'z0': 1}, 'z1': {'z1': 1}, 'y0': {'y0': 1}, 'y1': {'y1': 1},
          't00': {'1': 1, 'x0': -1, 'z0': -1, 'y0': -1}, 't10': {'1': 1, 'x0': -1, 'z1': -1, 'y1': -1},
          't01': {'1': 1, 'x1': -1, 'z0': -1, 'y1': -1}, 't11': {'1': 1, 'x1': -1, 'z1': -1, 'y0': -1},
          'bx': {'1': 1, 'x0': -1, 'x1': -1}, 'bz': {'1': 1, 'z0': -1, 'z1': -1}, 'by': {'1': 1, 'y0': -1, 'y1': -1},
          'one': {'1': 1}}
    qg0 = {'X0': {'X0': 1}, 'X1': {'X1': 1}, 'Z0': {'Z0': 1}, 'Z1': {'Z1': 1}, 'Y0': {'Y0': 1}, 'Y1': {'Y1': 1},
           'T00': {'1': 1, 'X0': -1, 'Z0': -1, 'Y0': -1}, 'T10': {'1': 1, 'X0': -1, 'Z1': -1, 'Y1': -1},
           'T01': {'1': 1, 'X1': -1, 'Z0': -1, 'Y1': -1}, 'T11': {'1': 1, 'X1': -1, 'Z1': -1, 'Y0': -1},
           'one': {'1': 1}}
    PV = ['x0', 'x1', 'z0', 'z1', 'y0', 'y1']
    QV = ['X0', 'X1', 'Z0', 'Z1', 'Y0', 'Y1']
    mons = [('1', '1')] + [(p, '1') for p in PV] + [('1', q) for q in QV] + [(p, q) for p in PV for q in QV]
    idx = {m: i for i, m in enumerate(mons)}
    target = np.zeros(len(mons))
    target[idx[('1', '1')]] = 1
    for p, q in [('x0', 'Z0'), ('x1', 'Z1'), ('z0', 'X0'), ('z1', 'X1'), ('y0', 'Y0'), ('y1', 'Y1')]:
        target[idx[(p, q)]] -= 1
    for sZ, sX, sY in itertools.product([0, 1], repeat=3):
        qg = dict(qg0)
        qg['hZ'] = {'Z1': 1, 'Z0': -1} if sZ == 0 else {'Z0': 1, 'Z1': -1}
        qg['hX'] = {'X1': 1, 'X0': -1} if sX == 0 else {'X0': 1, 'X1': -1}
        qg['hY'] = {'Y1': 1, 'Y0': -1} if sY == 0 else {'Y0': 1, 'Y1': -1}
        pairs = [(g, h) for g in pg for h in qg]
        A = np.zeros((len(mons), len(pairs)))
        for j, (g, h) in enumerate(pairs):
            for a, ca in pg[g].items():
                for b, cb in qg[h].items():
                    A[idx[(a, b)], j] += ca * cb
        r = linprog(np.ones(len(pairs)), A_eq=A, b_eq=target, bounds=(0, None), method='highs')
        used = [pairs[j] for j in range(len(pairs)) if r.status == 0 and r.x[j] > 1e-9]
        order = ('Z0<=Z1' if sZ == 0 else 'Z1<=Z0', 'X0<=X1' if sX == 0 else 'X1<=X0', 'Y0<=Y1' if sY == 0 else 'Y1<=Y0')
        print('case', order, 'certificate found' if r.status == 0 else 'NO CERTIFICATE', used)
