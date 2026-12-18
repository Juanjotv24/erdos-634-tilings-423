import geometry as v
from geometry import D, O, B, A, U
from itertools import product, combinations
from pathlib import Path

w = "CCxxxyxxxx"
seq = v.word_tiles(w, 44)
seed = v.fixed("a", True) | set(seq)


def L(s):
    return v.move(U, 1, -s)


def wall(i):
    return (i * D, 0)


def groups(p):
    ts = [a for a in seed if p in a.v]
    rays = []
    for a in ts:
        i = a.v.index(p)
        for tag in [i, (i - 1) % 3]:
            k = a.k[tag]
            if k != 1 and p[1] != 0 or p[1] == 0 and k != 3:
                rays.append((k, a.s * (1 if i == tag else -1), 1 if i == tag else -1))
    if p == L(75):
        rays = [(k, s, u) for k, s, u in rays if k != 0] + [(0, 1, -1)]
    if p == wall(16):
        rays = [(1, -1, -1), (4, 1, 1)]
    assert len(rays) == 2, rays

    def cand(k, s, u):
        return {
            t
            for t in v.options(p, k, -u)
            if t.s == -u * s and not any(v.overlap(a, t) for a in seed)
        }

    return sorted(set.intersection(*(cand(*r) for r in rays)), key=lambda a: a.name)


cuts = [32, 36, 40, 44, 59, 63, 67, 71, 75]


def info(a):
    return [a.h, a.k[0], a.s, *[x // (D >> 16) for x in a.v[0]]]


def decimal(a):
    return [(x / D, y / D) for x, y in a.v]


if __name__ == "__main__":
    for i in cuts + [16, 31, 46]:
        p = L(i) if i in cuts else wall(i)
        print(i, [decimal(t) for t in groups(p)])
