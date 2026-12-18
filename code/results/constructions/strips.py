from template import original

import json
from pathlib import Path

S = 16


def pt(x, y):
    return S * x, S * y


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def dif(p, q):
    return p[0] - q[0], p[1] - q[1]


def mul(n, p):
    return n * p[0], n * p[1]


def row(o, e, f, n, height=None):
    if height is None:
        height = n
    assert 0 < height <= n

    def p(i, j):
        return add(o, add(mul(i, e), mul(j, f)))

    for j in range(height):
        for i in range(n - j):
            yield p(i, j), p(i + 1, j), p(i, j + 1)
            if i + 1 < n - j:
                yield p(i + 1, j), p(i, j + 1), p(i + 1, j + 1)


def strip(m, q):
    b = 47 * m
    n, r = divmod(b - 16 - 15 * q, 16)
    assert q >= 0 and r == 0 and n >= 16

    yield from row(pt(0, 0), pt(4, 0), pt(4, 15), 4)

    for i in range(q):
        for j in range(15):
            x = 16 + 15 * i
            y = 4 * j
            A, B, C, D = pt(x, y), pt(x + 15, y), pt(x + 15, y + 4), pt(x, y + 4)
            yield A, B, C
            yield A, C, D
    P = pt(16 + 15 * q, 0)

    yield from row(P, pt(0, 4), pt(15, 4), 15)

    yield from row(P, pt(16, 0), (225, 60), n, 16)


def cap(k):
    obj = original()
    assert obj["scale"] == S
    for a, b, c in obj["tiles"]:
        yield from row(mul(k, a), dif(b, a), dif(c, a), k)


def T(m):
    assert m >= 8
    n = m
    while n % 4 or (n == m and n >= 16):
        for t in strip(n, n % 16):
            yield tuple(add(p, pt(16 * (m - n), 60 * (m - n))) for p in t)
        n -= 1
    for t in cap(n // 4):
        yield tuple(add(p, pt(16 * (m - n), 60 * (m - n))) for p in t)


def inside(p):
    x, y = p
    return y >= 0 and 180 * x >= 48 * y and 180 * x + 93 * y <= 180 * 141 * S


def models():
    for m in (16, 17, 18, 19):
        V = list(T(m))
        yield "T" + str(m), V
        if m == 19:
            yield "Parche_141", [t for t in V if all(map(inside, t))]
