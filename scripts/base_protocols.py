"""Exact check of the base protocols for K2, P3 (path 0-1-2) and K3 used in the paper."""
from fractions import Fraction as F

from common import max_acceptance

K2 = (2, [(0, 1)])
P3 = (3, [(0, 1), (1, 2)])
K3 = (3, [(0, 1), (1, 2), (0, 2)])
h, t, s, q = F(1, 2), F(1, 3), F(1, 6), F(1, 4)
CASES = [
    ('K2', 'X/Z', K2, {'XZ': h, 'ZX': h}, h),
    ('P3', 'X/Z', P3, {'ZXZ': h, 'XZX': h}, h),
    ('K3', 'X/Z', K3, {'XZZ': q, 'ZXZ': q, 'ZZX': q, 'XXX': q}, h),
    ('K2', 'X/Y/Z', K2, {'XZ': t, 'ZX': t, 'YY': t}, t),
    ('P3', 'X/Y/Z', P3, {'XZX': t, 'ZXZ': s, 'YYZ': s, 'ZYY': s, 'YXY': s}, t),
    ('K3', 'X/Y/Z', K3, {'XXX': s, 'XZZ': s, 'ZXZ': s, 'ZZX': s, 'YYY': t}, t),
]
if __name__ == '__main__':
    for name, lab, (n, e), prot, target in CASES:
        beta = max_acceptance(n, e, prot)
        print(f'{name:3s} {lab:6s} beta = {beta}   (target {target})', 'OK' if beta == target else 'FAIL')
        assert beta == target
