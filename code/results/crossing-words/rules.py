from replay import evidence, report

"""Check reusable contradictions in topological order."""
import sys
from pathlib import Path
from geometry import *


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

    total = 0
    words = []
    for w, proof in lines:
        roots = set(word_tiles(w, t0))
        assert (
            len(roots) == len(w)
            and all(restrict(t) for t in roots)
            and all(not overlap(a, b) for a, b in combinations(roots, 2))
        )
        assert all(type(x) is int for x in proof)
        stream = iter(proof)
        rules = []
        while True:
            i = next(stream, None)
            if i is None:
                break
            j, tag, side = (next(stream) for _ in range(3))
            a = mapping[i]
            b = None if j == -1 else mapping[j]
            n = next(stream)
            assert n >= 0
            extra = frozenset(mapping[next(stream)] for _ in range(n))
            assert len(extra) == n
            assert a in seed or a in extra
            assert b is None or b in seed or b in extra
            choices = support(a, tag, b, side)
            # A prior contradiction must discharge every remaining response.
            open_set = {
                v for v in choices if not any(v != c and overlap(v, c) for c in extra)
            }
            m = next(stream)
            assert m >= 0
            for _ in range(m):
                v = mapping[next(stream)]
                rule = next(stream)
                assert 0 <= rule < len(rules)
                assert all(c == v or c in extra for c in rules[rule])
                open_set.discard(v)
            assert not open_set
            rules.append(extra)
        assert rules and rules[-1] <= roots and w not in words
        total += len(rules)
        words.append(w)
    return words, total


def dag(c):
    path = evidence / "rules" / (c + ".json.gz")
    if not path.exists():
        return set(), 0
    data = json.loads(gzip.decompress(path.read_bytes()))
    result = set()
    n = 0
    for m, lines in data:
        mapping = dict(readtile(row) for row in m)
        assert len(mapping) == len(m)
        words, k = check(c, lines, mapping)
        assert result.isdisjoint(words)
        result.update(words)
        n += k
    print(c, "additional", len(result), "rules", n, flush=True)
    return result, n


if __name__ == "__main__":
    for c in sys.argv[1:]:
        dag(c)
