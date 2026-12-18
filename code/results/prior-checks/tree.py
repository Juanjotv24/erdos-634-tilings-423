from replay import evidence
import gzip
from collections import defaultdict, Counter
from itertools import chain
from math import gcd
from functools import lru_cache
import sys


def edges(t):
    return zip(t, t[1:] + t[:1])


def lex(p, q):
    x, y = q[0] - p[0], q[1] - p[1]
    g = gcd(x, y) * (1 if (x, y) > (0, 0) else -1)
    return x // g, y // g


def tri(s):
    z = list(map(int, s.split()[6:]))
    return tuple(zip(z[::2], z[1::2]))


W = list(map(tri, gzip.open(evidence / "catalogue.gz", "rt")))
assert len(W) == 23675
A = defaultdict(set)
B = []
for j, T in enumerate(W):
    terms = []
    for p, q in edges(T):
        d = lex(p, q)
        terms.extend([(p, d, 1), (q, d, -1)])
    for p, d, s in terms:
        A[p, d, s].add(j)
    B.append(terms)


def disj(U, V):
    for p, q in edges(U):
        if all(
            (q[0] - p[0]) * (r[1] - p[1]) <= (q[1] - p[1]) * (r[0] - p[0]) for r in V
        ):
            return True
    return False


def hit(i, j):
    return i and j and not (disj(W[i], W[j]) or disj(W[j], W[i]))


tree = iter(gzip.open(evidence / "tree.gz", "rt"))


def dfs(chosen, excluded, balance):
    global nodes
    nodes += 1
    i, forced = map(int, next(tree).split())
    assert 0 < i < len(W) and forced in (0, 1)
    assert i not in chosen and i not in excluded
    if forced:
        assert any(
            balance.get((p, d), 0) * s < 0
            and len(A[p, d, s] - excluded - chosen) == abs(balance[p, d])
            for p, d, s in B[i]
        )
    for include in [True] if forced else [True, False]:
        sel = chosen | {i} if include else chosen
        deltas = balance.copy()
        if include:
            if any(hit(i, j) for j in chosen):
                continue
            for p, d, s in B[i]:
                deltas[p, d] += s
            queue = [
                j
                for j in range(1, len(W))
                if j not in sel and j not in excluded and hit(i, j)
            ]
        else:
            queue = [i]
        no = excluded.union(queue)
        for j in queue:
            for p, d, s in B[j]:
                if not (A[p, d, s] - no):
                    for k in A[p, d, -s]:
                        if k not in no and k not in sel:
                            no.add(k)
                            queue.append(k)
        if any(
            v and len(A[p, d, -1 if v > 0 else 1] - sel - no) < abs(v)
            for (p, d), v in deltas.items()
        ):
            continue
        dfs(sel, no, deltas)


nodes = 0
dfs({0}, set(), Counter({(p, d): s for p, d, s in B[0]}))
assert next(tree, None) == None
assert nodes == 311
print("Verified all 311 nodes of the restricted tree for 284.")
