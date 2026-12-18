from template import original

import json
from pathlib import Path


def doble(p):
    return 2 * p[0], 2 * p[1]


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def subdivide(T):
    for a, b, c in T:
        u, v, w = add(a, b), add(b, c), add(c, a)
        yield doble(a), u, w
        yield doble(b), v, u
        yield doble(c), w, v
        yield u, v, w


def delta(n):
    for i in range(n):
        for j in range(i + 1):
            x, y = 4 * i, 15 * j
            yield (x, y), (x + 4, y), (x + 4, y + 15)
            if j < i:
                yield (x, y), (x, y + 15), (x + 4, y + 15)


def rhombus(dx, dy):
    for x in range(16, 76, dx):
        for y in range(0, 60, dy):
            yield (x, y), (x + dx, y), (x + dx, y + dy)
            yield (x, y), (x, y + dy), (x + dx, y + dy)


def collection(tris, s=1):
    return {tuple(sorted((s * x, s * y) for x, y in t)) for t in tris}


def variants():
    t4 = original()
    s = t4["scale"]
    large = collection(subdivide(t4["tiles"]))
    small = collection(delta(32))
    assert len(large) == 3008 and len(small) == 1024
    assert collection(small, s) <= large
    for name, T, k in [("Delta32", small, 1), ("T8", large, s)]:
        before = collection(rhombus(4, 15), k)
        after = collection(rhombus(15, 4), k)
        assert len(before) == len(after) == 120
        assert before <= T and not after & T
        yield name, {"scale": k, "tiles": sorted((T - before) | after)}
