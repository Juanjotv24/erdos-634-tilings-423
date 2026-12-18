"""Compute signed face areas by ordered boundary walks."""

from collections import defaultdict
from functools import cmp_to_key
from math import gcd
from fractions import Fraction as F


def det(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def edges_of(t):
    return zip(t, t[1:] + t[:1])


def exterior(ts, s):
    lines = defaultdict(lambda: defaultdict(int))
    boundary = ((0, 0), (141 * s, 0), (48 * s, 180 * s))
    for tr in [boundary] + [tuple(reversed(t)) for t in ts]:
        for p, q in edges_of(tr):
            x, y = q[0] - p[0], q[1] - p[1]
            g = gcd(x, y)
            if (x, y) < (0, 0):
                g = -g
            x //= g
            y //= g
            l = lines[x, y, x * p[1] - y * p[0]]
            l[p] += 1
            l[q] -= 1
    edges = []
    for L in lines.values():
        n = 0
        for p in sorted(L):
            if n:
                edges.append((prev, p) if n > 0 else (p, prev))
            n += L[p]
            prev = p
            assert -1 <= n <= 1
        assert n == 0
    points = set(p for e in edges for p in e)
    for p, q in edges:
        vs = sorted(
            (r for r in points if min(p, q) <= r <= max(p, q) and not det(p, q, r)),
            reverse=p > q,
        )
        yield from zip(vs, vs[1:])


def faces_of(ts, s):
    # Preconditions: valid counterclockwise tiles with disjoint interiors.
    edges = set(exterior(ts, s))
    outs = defaultdict(set)
    for u, v in edges:
        outs[u].add(v)

    def next_edge(u, v):
        if len(outs[v]) == 1:
            return v, next(iter(outs[v]))

        def group(w):
            d = det(v, u, w)
            return 0 if d < 0 else 1 if d == 0 else 2

        def compare(p, q):
            return group(p) - group(q) or det(v, p, q)

        return v, min(outs[v], key=cmp_to_key(compare))

    perm = {(u, v): next_edge(u, v) for u, v in edges}
    assert set(perm.values()) == edges
    res = []
    while edges:
        e = min(edges)
        start = e
        loop = []
        while True:
            edges.remove(e)
            loop.append(e[0])
            e = perm[e]
            if e == start:
                break
        area = F(sum(det((0, 0), p, q) for p, q in edges_of(loop)), 60 * s * s)
        res.append((area, loop))
    assert sum(a for a, r in res) == 423 - len(ts)
    # Holes require separate bookkeeping and are rejected here.
    if any(a <= 0 for a, r in res):
        raise ValueError("Hole or degenerate walk")
    return res
