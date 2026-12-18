from replay import evidence

import gzip
import json
from itertools import product
from pathlib import Path
from math import gcd
from functools import cmp_to_key, cache

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")

from fractions import Fraction

S = 1


@cache
def Z(k):
    if k == 3:
        return (1, 0)
    if k == 4:
        return (0, 1)
    d = 1 if k < 3 else -1
    return tuple(Fraction(u, 4) - v for u, v in zip(Z(k + d), Z(k + 2 * d)))


def subtract(q, p):
    return q[0] - p[0], q[1] - p[1]


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def add(p, v):
    return p[0] + v[0], p[1] + v[1]


def scale(t, v):
    return t * v[0], t * v[1]


def edges(V):
    return [(p, subtract(V[(i + 1) % 3], p)) for i, p in enumerate(V)]


O = (0, 0)


def norma2(p):
    x, y = p
    return x * x + y * y + Fraction(x * y, 4)


def legal(t):
    return (
        t >= 0
        and int(t) == t
        and any((t - 15 * j) % 4 == 0 for j in range(int(t) // 15 + 1))
    )


@cache
def shape(h, j, s):
    K = (j, j + 1, j + 3) if h else (j, j + 2, j + 3)
    V = tuple(scale(s * l, Z(k)) for k, l in zip(K, (4, 15, 16) if h else (16, 15, 4)))
    assert add(add(*V[:2]), V[2]) == (0, 0) and det(*V[:2]) > 0
    return K, V


import classes, required

B = ((0, 0), (141, 0), (48, 180))


def inside(p):
    x, y = p
    return y >= 0 and 180 * x >= 48 * y and 180 * x + 93 * y <= 180 * 141


def filter_boundary(code, ending, extra, without_H3):
    segments = None
    if extra and code == 73 and not without_H3:
        from words import words, length

        segments = set()
        for w in words(code)[2]:
            t = 0
            for letra in w:
                b = t + length[letra]
                segments.add((t, b, 16 if letra in "bc" else 225))
                t = b
            assert t == code
    reachable = {0}
    for t in range(193):
        if t in reachable:
            for l in (
                (15, 16) if t < 60 or 60 < t < 64 or t in (77, 78, 93) else (4, 15, 16)
            ):
                reachable.add(t + l)

    if code <= 61:
        n = (code - 16) // 15
        word = (
            [4] * 4
            + [15] * n
            + [16] * 4
            + [15] * (3 - n)
            + ([16] if ending == "c" else [4] * 4)
        )
        limits = {0}
        for l in word:
            limits.add(max(limits) + l)
        assert max(limits) == 141

    def pos(q):
        if not inside(q):
            return False
        t, y = q
        if not y:
            if code <= 61:
                return t in limits
            if t <= code:
                return legal(t) and legal(code - t)
            if t < code + 64:
                return (t - code) % 16 == 0
            return legal(t - code - 64) and legal(141 - t)
        for k, r in [(6, O), (0, B[1])]:
            if det(subtract(q, r), Z(k)) == 0:
                u = Fraction(y, Z(k)[1] * (-1 if k == 6 else 1))
                if extra and 192 - u not in reachable:
                    return False
                if not legal(u) or not legal(192 - u):
                    return False
        return True

    @cache
    def allowed(U):
        if not all(map(pos, U)):
            return False
        for p, q in zip(U, U[1:] + U[:1]):
            if p[1] or q[1]:
                continue
            t = p[0]
            v = q[0]
            if code <= 61:
                if any(t < i < v for i in limits):
                    return False
            elif not (
                v <= code
                or t >= code + 64
                or code <= t < v <= code + 64
                and v - t == 16
            ):
                return False
            if extra and code > 61 and code != 77 and v <= code:
                if norma2(subtract(next(iter(set(U) - {p, q})), q)) == 256:
                    return False
                if v == code and v - t == 16:
                    return False
                if without_H3 and t < 16 and v - t != 4:
                    return False
                if without_H3 and t >= 16 and not legal(t - 16):
                    return False
            (R,) = set(U) - {p, q}
            if (
                segments is not None
                and v <= code
                and (t, v, norma2(subtract(R, q))) not in segments
            ):
                return False
            for h, a in ((t, q), (141 - v, p)):
                l = norma2(subtract(R, a))
                if (l == 256 and h <= 50) or (l == 16 and h in (4, 8, 12)):
                    return False
        return True

    return allowed


def overlap(V, W):
    for U, X in ((V, W), (W, V)):
        for p, d in edges(U):
            if max(det(d, subtract(q, p)) for q in X) <= 0:
                return False
    return True


def incidences(V, K):
    return {
        (p, k, s) for i, k in enumerate(K) for p, s in ((V[i], 1), (V[(i + 1) % 3], -1))
    }


def geometry(mask, D, meta, C, code, ending, extra=False):
    assert type(D) is int and D > 0 and meta[:2] == [None, None]
    allowed = filter_boundary(code, ending, extra, 6 not in mask)
    import heights

    A = heights.vertices(dict(heights.classes(mask)))

    def permitted(p):
        q = scale(4096, p)
        assert all(int(x) == x for x in q)
        return A(tuple(map(int, q)))

    tiles = {1: B}
    signatures = {1: {(p, k, -s) for p, k, s in incidences(B, (3, 0, 6))}}
    for n, (h, j, s, (x, y)) in enumerate(meta[2:], 2):
        assert all(type(u) is int for u in (x, y, h, j, s))
        assert h in (0, 1) and s in (-1, 1)
        assert 2 * j + h in mask
        p = (Fraction(x, D), Fraction(y, D))
        K, V = shape(h, j, s)
        T = p, add(p, V[0]), subtract(p, V[2])
        assert all(inside(p) for p in T)
        tiles[n] = T
        signatures[n] = incidences(T, K)

    assert len({frozenset(v) for v in tiles.values()}) == len(tiles)

    @cache
    def candidates(p, k, s, orient=0):
        out = set()
        for h, j, sign in product((0, 1), range(k - 3, k + 1), (-1, 1)):
            if (orient and sign != orient) or 2 * j + h not in mask:
                continue
            K, V = shape(h, j, sign)
            if k not in K:
                continue
            i = K.index(k)
            if s == -1:
                i = (i + 1) % 3
            U = (p, add(p, V[i]), subtract(p, V[i - 1]))
            if allowed(U) and all(map(permitted, U)):
                out.add(frozenset(U))
        return out

    def implies(n, positives):
        for p, k, s in signatures[n]:
            if (p, k, -s) in signatures[1]:
                continue
            if not all((p, k, -s) in signatures[m] for m in positives):
                continue
            covered = {frozenset(tiles[m]) for m in positives}
            missing = candidates(p, k, -s) - covered
            if not missing or (
                n != 1 and all(overlap(tiles[n], tuple_ccw(u)) for u in missing)
            ):
                return True
        return False

    def dupla(i, j, positives):
        for p, k, s in signatures[i] & signatures[j]:
            if (p, k, -s) in signatures[1]:
                continue
            if not all((p, k, -s) in signatures[v] for v in positives):
                continue
            covered = {frozenset(tiles[t]) for t in positives}
            for d in (-1, 1):
                missing = candidates(p, k, -s, d) - covered
                if all(
                    any(overlap(tiles[n], tuple_ccw(u)) for n in (i, j))
                    for u in missing
                ):
                    return True
        return False

    double = 0
    fijas_perm = {frozenset(v) for v in required.base(code, ending)}
    L = (code, 0)
    possible = {
        U
        for U in candidates(L, 1, 1)
        if any(add(L, scale(-l, Z(1))) in U for l in (4, 16))
    }
    assert possible
    groups = [possible]
    enlaces = {}
    excluye = set()
    if extra:
        groups[0] = {U for U in possible if norma2(subtract(*(U - {L}))) == 225}
        assert groups[0]
        from support import apex_steps

        vectores = {
            frozenset(shape(i % 2, i // 2, s)[1]) for i in mask for s in (-1, 1)
        }

        def viable(U):
            V = tuple_ccw(U)
            return frozenset(d for p, d in edges(V)) in vectores and all(
                map(permitted, V)
            )

        G, enlaces, excluye = apex_steps(viable)
        groups += G
        if code > 61 and 6 not in mask:
            fijas_perm.update(
                frozenset(((i, 0), (i, 15), (i + 4, 15))) for i in (4, 8, 12)
            )
            fijas_perm.update(
                frozenset(((i, 0), (i + 4, 0), (i + 4, 15))) for i in range(0, 16, 4)
            )
    for row in C:
        assert all(type(x) is int and abs(x) in tiles for x in row)
        if row == [1]:
            continue
        pos = [x for x in row if x > 0]
        neg = [-x for x in row if x < 0]
        if not neg and code is not None:
            choices = {frozenset(tiles[i]) for i in pos}
            assert fijas_perm.intersection(choices) or any(
                g <= choices for g in groups
            ), row
        elif len(neg) == 2:
            i, j = neg
            assert 1 < i < len(meta) and 1 < j < len(meta) and i != j and 1 not in pos
            if frozenset((frozenset(tiles[i]), frozenset(tiles[j]))) in excluye:
                continue
            if pos or not overlap(tiles[i], tiles[j]):
                assert dupla(i, j, pos), row
                double += 1
        else:
            assert len(neg) == 1 and 1 not in pos
            U = frozenset(tiles[neg[0]])
            if U in enlaces and enlaces[U] <= {frozenset(tiles[i]) for i in pos}:
                continue
            assert implies(neg[0], pos), row
    return None, double


def tuple_ccw(u):
    p, q, r = u
    return (p, q, r) if det(subtract(q, p), subtract(r, p)) > 0 else (p, r, q)


def logic(C, proof, n):
    base = list(C)
    for row, hints in proof:
        assert all(type(x) is int and 0 < abs(x) < n for x in row)
        false_literals = set(row)
        assert not any(-x in false_literals for x in row)
        conflict = False
        for i in hints:
            assert type(i) is int and 0 <= i < len(base) and not conflict
            free = 0
            for v in base[i]:
                if v not in false_literals:
                    if -v in false_literals:
                        break
                    assert not free
                    free = v
            else:
                if free:
                    false_literals.add(-free)
                else:
                    conflict = True
        assert conflict
        base.append(row)
    assert proof and base[-1] == []


def check(mid, branch):
    code = int(branch[:2])
    ending = branch[2:]
    mask = tuple(i if mid > 0 else 7 - i for i in placed[abs(mid) - 1])
    pref = "borde" if mid == 12 or (mid in (53, 50) and branch != "77") else "pak"
    path = evidence / (f"c{pref}{mid}_{ending}{code}.cert.gz")
    with gzip.open(path, "rt", encoding="utf-8") as f:
        D, meta, C, P = json.load(f)
    _, double = geometry(mask, D, meta, C, code, ending, pref == "borde")
    logic(C, P, len(meta))
    print("OK", mid, branch, len(meta) - 2, len(C), len(P), double)


placed = classes.cases()
branches = ("16", "31", "46", "61a", "61c", "65", "69", "73", "77")


def needed(branch):
    classes = set()
    vectores = {
        frozenset(shape(h, j, s)[1]): 2 * j + h
        for h, j, s in product((0, 1), range(-3, 7), (-1, 1))
    }
    for v in required.base(int(branch[:2]), branch[2:]):
        classes.add(vectores[frozenset(d for p, d in edges(v))])
    return classes


additional = {53: ["73"], 50: ["73"]}


def coverage():
    remaining = [4, 12, 34, 41, 42, 50, 51, 53]
    survivors = set()
    for branch in branches:
        f = needed(branch)
        assert 1 in f
        candidates = []
        for n in remaining:
            for mid in (n, -n):
                mask = {i if mid > 0 else 7 - i for i in placed[n - 1]}
                if not f <= mask:
                    continue
                if not any(
                    k == 1 and l in (4, 16)
                    for i in mask
                    for k, l in zip(
                        classes.dirs(i), (4, 15, 16) if i % 2 else (16, 15, 4)
                    )
                ):
                    continue
                if mid == 42 or branch == "77" or branch in additional.get(mid, ()):
                    check(mid, branch)
                else:
                    candidates.append(mid)
                    survivors.add(abs(mid))
        assert candidates == (
            [-34]
            if branch in ("16", "31", "46")
            else []
            if branch == "77"
            else [4, 12, -34, 41, 51]
            if branch == "73"
            else [4, 12, -34, 41, 50, 51, 53]
        )
        print("base", branch, "requires", classes.name(f), "pending", *candidates)
    assert survivors == set(remaining) - {42}
    print("remaining up to reflection", sorted(survivors))


if __name__ == "__main__":
    coverage()
