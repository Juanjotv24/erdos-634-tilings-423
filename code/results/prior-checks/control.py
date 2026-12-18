from replay import evidence
import gzip
from itertools import combinations


def cross(a, b, p):
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def edges(w):
    return zip(w, w[1:] + w[:1])


def area(w):
    return abs(cross(*w))


def sep(u, v):
    return any(all(cross(a, b, p) <= 0 for p in v) for a, b in edges(u))


def sq(a, b):
    x, y = a[0] - b[0], a[1] - b[1]
    return 2 * x * x + x * y + 2 * y * y


def lengths(w):
    return sorted(sq(a, b) for a, b in edges(w))


def read(s):
    row = list(map(int, s.split()))[6:]
    return list(zip(row[::2], row[1::2]))


W = list(map(read, gzip.open(evidence / "positive.gz", "rt")))
T = W[0][::-1]
I = gzip.open(evidence / "witness.gz", "rt").read().splitlines()
assert I[0].startswith("YES")
Z = [W[i] for i in map(int, I[1].split())]
assert len(Z) == 44
assert lengths(T) == [2 * 16**2 * d * d for d in [16, 16, 22]]
assert all(lengths(w) == [2 * 16**2 * d * d for d in [2, 3, 4]] for w in Z)
assert all(cross(*w) > 0 for w in Z)
assert all(cross(a, b, p) >= 0 for w in Z for p in w for a, b in edges(T))
assert all(sep(u, v) or sep(v, u) for u, v in combinations(Z, 2))
assert area(T) == sum(map(area, Z))
print("Verified the 44-tile control including all 946 pairs.")
