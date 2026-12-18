import json, sys
from pathlib import Path

F = 16


def pt(x, y):
    return F * x, F * y


def add(p, v, n=1):
    return (p[0] + n * v[0], p[1] + n * v[1])


def step(p, q, n):
    x, y = add(q, p, -1)
    assert x % n == 0 and y % n == 0
    return x // n, y // n


O = pt(0, 0)
A = pt(64, 240)
B = pt(188, 0)
C = pt(64, 0)
E = pt(128, 0)
D = (2884, 240)
Q = add(D, pt(-60, 0))


def template():
    fixed = []
    rhombi = []

    def zone(label, p, v, w, n, strip=False):
        def P(i, j):
            return add(add(p, v, i), w, j)

        def pair(a, b, c, d):
            return [(a, b, c), (b, c, d)]

        for j in range(1 if strip else n):
            m = n if strip else n - 1 - j
            for i in range(0, m - m % 4, 4):
                t, u = [], []
                r = P(i, j)
                h = step(r, P(i, j + 1), 4)
                for k in range(4):
                    t.extend(
                        pair(
                            P(i + k, j),
                            P(i + k + 1, j),
                            P(i + k, j + 1),
                            P(i + k + 1, j + 1),
                        )
                    )
                    a = add(r, h, k)
                    b = add(a, v, 4)
                    u.extend(pair(a, b, add(a, h), add(b, h)))
                rhombi.append((label + f"_{i}_{j}", t, u))
            for i in range(m - m % 4, m):
                fixed.extend(pair(P(i, j), P(i + 1, j), P(i, j + 1), P(i + 1, j + 1)))
            if not strip:
                fixed.append((P(m, j), P(m + 1, j), P(m, j + 1)))

    for name, p, x, y, n in [
        ("L", O, C, A, 16),
        ("M", C, Q, A, 15),
        ("R", D, Q, A, 15),
        ("H", E, Q, C, 4),
    ]:
        zone(name, p, step(p, x, n), step(p, y, n), n)
    zone("P", B, step(B, E, 15), step(B, D, 1), 15, True)
    return fixed, rhombi


def build(keys):
    fixed, rs = template()
    if keys == {"todo"}:
        keys = {k for k, t, u in rs}
    assert keys <= {k for k, t, u in rs}
    return fixed + [tri for k, a, b in rs for tri in (b if k in keys else a)]


def original():
    return {"scale": F, "tiles": build(set())}
