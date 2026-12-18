import json, sys
from itertools import combinations


def generate(f):
    assert f >= 2
    a, b, c = f, f * f - 1, f * f
    s = c

    def P(x, y):
        return (s * x, s * y)

    def add(p, q, i=1):
        return (p[0] + i * q[0], p[1] + i * q[1])

    def step(p, q, n):
        x, y = add(q, p, -1)
        assert not x % n and not y % n
        return x // n, y // n

    O = P(0, 0)
    A = P(a * c, b * c)
    B = P(a * (3 * c - 1), 0)
    C = P(a * c, 0)
    E = P(2 * a * c, 0)
    D = add(P(3 * a * b, b), (f, 0))
    Q = add(D, P(-a * b, 0))

    def dist(p, q):
        x, y = add(q, p, -1)
        return f * (x * x + y * y) + x * y

    def det(p, q, r):
        x, y = add(q, p, -1)
        u, v = add(r, p, -1)
        return x * v - y * u

    ts = []

    def zone(origin, r, t, n, cambiar=False, strip=False):
        v = step(origin, r, n)
        w = step(origin, t, 1 if strip else n)

        def X(i, j):
            return add(add(origin, v, i), w, j)

        def celda(x, y, z, d):
            ts.extend([(x, y, z), (y, z, d)])

        for j in range(1 if strip else n):
            m = n if strip else n - 1 - j
            i0 = 0
            if cambiar and j == n - f - 1:
                assert m == f
                h = step(X(0, j), X(0, j + 1), f)
                for k in range(f):
                    p = add(X(0, j), h, k)
                    q = add(p, v, f)
                    celda(p, q, add(p, h), add(q, h))
                i0 = f
            for i in range(i0, m):
                celda(X(i, j), X(i + 1, j), X(i, j + 1), X(i + 1, j + 1))
            if not strip:
                ts.append((X(m, j), X(m + 1, j), X(m, j + 1)))

    zone(O, C, A, c, True)
    zone(C, Q, A, b)
    zone(D, Q, A, b, True)
    zone(E, Q, C, a)
    zone(B, E, D, b, strip=True)
    assert len(ts) == c * (3 * c - 1)
    assert sum(abs(det(*t)) for t in ts) == det(O, B, A)
    chk = [f * s * s * u * u for u in (a, b, c)]
    sides = [(O, B), (B, A), (A, O)]
    for t in ts:
        assert sorted(dist(x, y) for x, y in combinations(t, 2)) == chk
        assert all(det(x, y, p) >= 0 for p in t for x, y in sides)
    for endpoint in O, B:
        edges = []
        for t in ts:
            for x, y in combinations(t, 2):
                if det(A, endpoint, x) or det(A, endpoint, y):
                    continue
                if dist(A, x) > dist(A, y):
                    x, y = y, x
                (third,) = set(t) - {x, y}
                edges.append((dist(A, x), x, y, third))
        p = A
        for i, (_, x, y, r) in enumerate(sorted(edges)):
            assert x == p
            if i < f:
                assert dist(x, y) == chk[2] and dist(y, r) == chk[0]
            if i == f:
                assert dist(x, y) == chk[0]
            p = y
        assert p == endpoint and len(edges) > f
    return {"scale": s, "tiles": ts, "f": f}
