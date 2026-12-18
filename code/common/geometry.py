from replay import evidence, report

"""Exact oblique geometry and exhaustive incidence trees."""
from functools import lru_cache, cache
from pathlib import Path
from itertools import combinations
import gzip, sys, json

# In the basis (1,z), division is exact or fails.
if not __debug__:
    raise RuntimeError("Run without -O")
D = 2**72
O = (0, 0)
A = (48 * D, 180 * D)
B = (141 * D, 0)
U = (61 * D, 0)


@cache
def z(k):
    if k == 3:
        return D, 0
    if k == 4:
        return 0, D
    r = 1 if k < 3 else -1
    x, y = z(k + r)
    a, b = z(k + 2 * r)
    assert x % 4 == y % 4 == 0
    return x // 4 - a, y // 4 - b


def add(p, v):
    return p[0] + v[0], p[1] + v[1]


def move(p, k, n):
    x, y = z(k)
    return p[0] + x * n, p[1] + y * n


def det(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def d(p, q):
    x = p[0] - q[0]
    y = p[1] - q[1]
    return 4 * x * x + x * y + 4 * y * y


def legal(n):
    return any((n - 15 * i) % 4 == 0 for i in range(n // 15 + 1)) if n >= 0 else False


right = {move(B, 0, i) for i in range(193) if legal(i) and legal(192 - i)}
left = {move(O, 6, -i) for i in range(193) if legal(i) and legal(192 - i)}
base = {
    (i * D, 0)
    for i in (0, 4, 8, 12, 16, 31, 46, 61, 77, 93, 109, 125, 129, 133, 137, 141)
}


def point(p):
    x, y = p
    if y < 0 or y == 0 and p not in base:
        return False
    r = 180 * (141 * D - x) - 93 * y
    l = 180 * x - 48 * y
    return (r > 0 or r == 0 and p in right) and (l > 0 or l == 0 and p in left)


class Tile:
    __slots__ = ("v", "h", "k", "s", "x", "y", "X", "Y", "inc", "name")

    def __init__(self, h, j, s, p):
        assert h in (0, 1) and s in (-1, 1)
        self.name = (h, j, s, p)
        self.h = h
        self.s = s
        self.k = (j, j + 1, j + 3) if h else (j, j + 2, j + 3)
        ls = (4, 15, 16) if h else (16, 15, 4)
        q = move(p, j, ls[0] * s)
        r = move(q, self.k[1], ls[1] * s)
        assert move(r, j + 3, ls[2] * s) == p and det(p, q, r) == 60 * D * D
        self.v = (p, q, r)
        self.inc = tuple(
            (self.v[(i + u) % 3], k, 1 - 2 * u)
            for i, k in enumerate(self.k)
            for u in (0, 1)
        )
        x, y = zip(*self.v)
        self.x = min(x)
        self.X = max(x)
        self.y = min(y)
        self.Y = max(y)


@cache
def tile(h, j, s, p):
    return Tile(h, j, s, p)


def sep(v, w):
    a, b, c = w
    for i, p in enumerate(v):
        q = v[(i + 1) % 3]
        if det(p, q, a) <= 0 and det(p, q, b) <= 0 and det(p, q, c) <= 0:
            return True
    return False


def overlap(a, b):
    return a.X > b.x and a.x < b.X and a.Y > b.y and a.y < b.Y and conflict(a, b)


@lru_cache(maxsize=250000)
def conflict(a, b):
    return not sep(a.v, b.v) and not sep(b.v, a.v)


@cache
def options(p, k, w):
    """Anchor a tile at incidence (point, line, sign). Check all 12 placements."""
    res = []
    for h, ds, ls in ((0, (0, 2, 3), (16, 15, 4)), (1, (0, 1, 3), (4, 15, 16))):
        for i, k0 in enumerate(ds):
            for s in (1, -1):
                j = k - k0
                a = p
                for r in reversed(range(i + (w < 0))):
                    a = move(a, j + ds[r], -s * ls[r])
                t = tile(h, j, s, a)
                assert (p, k, w) in t.inc
                if all(point(q) for q in t.v):
                    res.append(t)
    return res


def find(v):
    """Identify a prescribed seed triangle. This short lookup never filters responses."""
    p = min(v)
    for k in range(-1, 7):
        for w in (-1, 1):
            for a in options(p, k, w):
                if frozenset(a.v) == frozenset(v):
                    return a
    raise ValueError(v)


def initial(ending, cross):
    V = (125 * D, 0)

    def grid(origin, u, v):
        def p(i, j):
            return (origin[0] + u[0] * i + v[0] * j, origin[1] + u[1] * i + v[1] * j)

        for i in range(4):
            for j in range(4 - i):
                yield p(i, j), p(i + 1, j), p(i, j + 1)
                if i + j < 3:
                    yield p(i + 1, j), p(i, j + 1), p(i + 1, j + 1)

    yield from grid(O, (4 * D, 0), (4 * D, 15 * D))
    yield from grid(U, (16 * D, 0), move(O, 1, -15))
    for x in (16, 31, 46):
        p = (x * D, 0)
        yield p, move(p, 3, 15), move(p, 1, -16)
    if ending == "a":
        for x in (125, 129, 133, 137):
            p = (x * D, 0)
            q = move(p, 3, 4)
            r = move(p, 0, 16)
            s = move(q, 0, 16)
            yield p, q, s
            yield p, r, s
    else:
        assert ending == "c"
        yield V, B, move(B, 0, 4)
    if cross:
        yield move(U, 1, -60), move(U, 1, -75), move(B, 0, 16)


@cache
def fixed(ending, cross):
    src = list(initial(ending, cross))
    ts = [find(v) for v in src]
    assert len(ts) == (43 if ending == "a" else 36) + cross
    assert not any(overlap(a, b) for a, b in combinations(ts, 2))
    return frozenset(ts)


WALL = {(O, 3, 1), (B, 3, -1), (B, 0, 1), (A, 0, -1), (A, 6, 1), (O, 6, -1)}
abc = {
    "a": (4, 15),
    "x": (4, 16),
    "b": (15, 4),
    "y": (15, 16),
    "c": (16, 4),
    "C": (16, 15),
}


def word_tiles(w, meta):
    L = []
    n = 0
    start_of_b = 0
    for s in w:
        l, a = abc[s]
        if l == 15:
            start_of_b = n
        p = move(U, 1, -n)
        q = move(p, 1, -l)
        choices = []
        for t in options(p, 1, 1):
            if q in t.v and t.s == -1:
                (r,) = set(t.v) - {p, q}
                if d(q, r) == 4 * (a * D) ** 2:
                    choices.append(t)
        (t,) = choices
        L.append(t)
        n += l
    assert n == (75 if meta else 60) and start_of_b == meta
    return L


def readtile(row):
    assert len(row) == 6 and all(type(x) is int for x in row)
    i, h, j, s, x, y = row
    return i, tile(h, j, s, (x * (D >> 38), y * (D >> 38)))


# A node selects one or two incidences.
# Require every admissible response exactly once.
def check(code, lines, mapping):
    t0 = int(code[1:])
    stop = 75 if t0 else 60
    seed = fixed(code[0], bool(t0))
    loc = {
        move(U, 1, -i): i
        for i in range(stop + 1)
        if i % 4 == 0
        and (t0 == 0 or i <= t0)
        or t0
        and i >= t0 + 15
        and (i - 15) % 4 == 0
    }

    def restrict(t):
        if t.s == -1 and 1 in t.k:
            j = t.k.index(1)
            p = t.v[j]
            q = t.v[(j + 1) % 3]
            if 4 * (p[0] - U[0]) == 15 * p[1] and p[0] >= U[0] and 4 * p[1] < stop * D:
                if p not in loc or q not in loc or loc[p] < t0 < loc[q]:
                    return False
        return not any(overlap(a, t) for a in seed if a != t)

    @cache
    def support(a, tag, b, side):
        assert 0 <= tag < 6
        p, k, w = a.inc[tag]
        assert (p, k, w) not in WALL
        if b is not None:
            assert b != a and (p, k, w) in b.inc and side in (-1, 1)
        else:
            assert not side
            if k == 1 and w == -1 and a.s == -1 and p in loc and loc[p] < stop:
                side = -1
        return [
            v for v in options(p, k, -w) if (not side or v.s == side) and restrict(v)
        ]

    nodes = 0

    def visit():
        nonlocal nodes
        nodes += 1
        i, j, tag, side, count = (next(stream) for _ in range(5))
        a = mapping[i]
        b = None if j == -1 else mapping[j]
        assert a in chosen and (b is None or b in chosen)
        valid = support(a, tag, b, side)
        missing = set()
        for v in valid:
            if v in chosen:
                raise AssertionError(("already covered", i, tag))
            if not any(overlap(v, c) for c in extra):
                missing.add(v)
        assert count == len(missing), (code, w, count, len(missing), i, j, tag, side)
        for _ in range(count):
            v = mapping[next(stream)]
            missing.remove(v)
            chosen.add(v)
            extra.append(v)
            visit()
            extra.pop()
            chosen.remove(v)
        assert not missing

    checked = set()
    for w, proof in lines:
        assert w not in checked and set(w) <= set(abc)
        extra = word_tiles(w, t0)
        chosen = set(extra) | seed
        assert all(restrict(t) for t in extra) and not any(
            overlap(a, b) for a, b in combinations(extra, 2)
        )
        assert all(type(x) is int for x in proof)
        stream = iter(proof)
        visit()
        assert next(stream, None) is None
        checked.add(w)
    return checked, nodes


def verify(c):
    universe = set()
    nodes = 0
    data = json.loads(
        gzip.decompress((evidence / "trees" / (c + ".json.gz")).read_bytes())
    )
    for m, lines in data:
        mapping = dict(readtile(row) for row in m)
        assert len(mapping) == len(m)
        checked, n = check(c, lines, mapping)
        assert not checked.intersection(universe)
        universe.update(checked)
        nodes += n
    print(c, len(universe), "exclusions", nodes, "nodes", flush=True)
    return universe, nodes


if __name__ == "__main__":
    for c in sys.argv[1:]:
        verify(c)
