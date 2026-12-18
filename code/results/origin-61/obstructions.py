import gzip
from replay import evidence
from fractions import Fraction as F
import json
from pathlib import Path
from witnesses import det, disjoint, sides, d

root = evidence


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def mul(n, p):
    return n * p[0], n * p[1]


def dif(q, p):
    return add(q, mul(-1, p))


def rotate(x):
    u, v = x
    return -v, u + F(v, 4)


def z(k):
    if k == 3:
        return (1, 0)
    if k > 3:
        return rotate(z(k - 1))
    u, v = z(k + 1)
    return F(u, 4) + v, -u


def candidates(p, k):
    for j in range(k - 3, k + 1):
        for ds, ls in [((0, 1, 3), (4, 15, 16)), ((0, 2, 3), (16, 15, 4))]:
            if k - j not in ds:
                continue
            u = ds.index(k - j)
            for s in (-1, 1):
                ar = [mul(s * l, z(j + r)) for r, l in zip(ds, ls)]
                assert add(add(*ar[:2]), ar[2]) == (0, 0)
                tri = (dif(p, ar[u]), p, add(p, ar[(u + 1) % 3]))
                assert det(*tri) == 60 and sorted(d(a, b) for a, b in sides(tri)) == [
                    64,
                    900,
                    1024,
                ]
                yield tri


def test(t, ending):
    obj = json.loads(
        gzip.decompress((root / f"crossing{t}_{ending}.json.gz").read_bytes())
    )
    T = []
    for tri in obj["tiles"]:
        i, j, k = [mul(F(1, obj["scale"]), p) for p in tri]
        T.append((i, j, k) if det(i, j, k) > 0 else (i, k, j))
    p = (F(303, 4), 21) if t == 20 else (F(159, 2), 22)

    indices = (54, 58, 59) if t == 20 else (59, 61, 62)
    trio = [T[i] for i in indices]
    # Direct determinant check in O12.
    v = (F(1, 4), -1)
    assert trio[2][:2] == (p, add(p, mul(16, v)))
    assert add(p, v) in trio[0]
    assert sorted(det(p, add(p, v), w) for w in trio[0]) == (
        [-16, -15, 0] if t == 20 else [-4, -4, 0]
    )
    q = add(p, mul(F(-1, 2), v))
    assert [det(a, b, q) for a, b in sides(trio[1])] == [2, F(225, 4), F(7, 4)]
    L = list(candidates(p, 2))
    assert len(set(L)) == len(L) == 12
    assert any(
        a == p and det((0, 0), z(2), dif(b, a)) == 0
        for tri in trio
        for a, b in sides(tri)
    )
    assert all(any(not disjoint(v, w) for w in trio) for v in L)
    assert 0 < p[1] and 180 * p[0] + 93 * p[1] < 180 * 141 and 180 * p[0] > 48 * p[1]
    print("Obstruction", ending, t, "three tiles, all 12 candidates excluded")


if __name__ == "__main__":
    for t in (20, 24):
        for ending in "ac":
            test(t, ending)
