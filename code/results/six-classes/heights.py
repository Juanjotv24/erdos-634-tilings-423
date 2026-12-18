import gzip
import json
from itertools import product
from pathlib import Path
from math import gcd
from functools import cmp_to_key, cache

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")


S = 4096
Z = {3: (S, 0), 4: (0, S)}
for i in [*range(5, 10), *range(2, -4, -1)]:
    s = 1 if i < 3 else -1
    Z[i] = tuple(x // 4 - y for x, y in zip(Z[i + s], Z[i + 2 * s]))
    assert all(4 * (u + w) == v for u, v, w in zip(Z[i], Z[i + s], Z[i + 2 * s]))
B = ((0, 0), (141 * S, 0), (48 * S, 180 * S))


def subtract(q, p):
    return q[0] - p[0], q[1] - p[1]


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def add(p, v):
    return p[0] + v[0], p[1] + v[1]


def scale(t, v):
    return t * v[0], t * v[1]


def inside(p):
    x, y = p
    return y >= 0 and 180 * x >= 48 * y and 180 * x + 93 * y <= 180 * 141 * S


def edges(V):
    return [(p, subtract(V[(i + 1) % 3], p)) for i, p in enumerate(V)]


assert [v for _, v in edges(B)] == [
    scale(t, Z[k]) for k, t in [(3, 141), (0, 192), (6, 192)]
]


def classes(mask):
    for i in mask:
        j, h = divmod(i, 2)
        K = (j, j + 1, j + 3) if h else (j, j + 2, j + 3)
        L = (4, 15, 16) if h else (16, 15, 4)
        for sign in (1, -1):
            V = tuple(scale(sign * l, Z[k]) for k, l in zip(K, L))
            assert add(add(*V[:2]), V[2]) == (0, 0) and det(*V[:2]) > 0
            yield (h, j, sign), (K, V)


def vertices(formas):
    from heapq import heappop, heappush
    from functools import reduce

    def admite(steps):
        g = reduce(gcd, steps)
        P = {w // g for w in steps if w}
        m = min(P)
        ending = [(0, 0)]
        dist = {0: 0}
        while ending:
            d, r = heappop(ending)
            if d != dist[r]:
                continue
            for w in P:
                j = (r + w) % m
                if j not in dist or d + w < dist[j]:
                    dist[j] = d + w
                    heappush(ending, (d + w, j))
        return lambda u: u >= 0 and u % g == 0 and u // g >= dist[(u // g) % m]

    tests = []
    vectores = {v for _, V in formas.values() for v in V}
    for k in {i for K, _ in formas.values() for i in K}:
        vals = [det(Z[k], p) for p in B]
        tests.append(
            (Z[k], min(vals), max(vals), admite({abs(det(Z[k], v)) for v in vectores}))
        )
    bordes = []
    for p, k, d in zip(B, (3, 0, 6), (141, 192, 192)):
        ok = admite({v for v in [4, 15, 16] if scale(v, Z[k]) in vectores})
        bordes.append(
            (
                p,
                Z[k],
                {add(p, scale(i, Z[k])) for i in range(d + 1) if ok(i) and ok(d - i)},
            )
        )

    @cache
    def valido(p):
        if not inside(p):
            return False
        for a, v, L in bordes:
            if not det(v, subtract(p, a)) and p not in L:
                return False
        for v, m, M, t in tests:
            h = det(v, p)
            if not t(h - m) or not t(M - h):
                return False
        return True

    return valido
