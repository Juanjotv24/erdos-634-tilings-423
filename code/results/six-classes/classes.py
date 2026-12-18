from itertools import product, combinations
from fractions import Fraction


def dirs(i):
    j, h = divmod(i, 2)
    return (j, j + 2 - h, j + 3)


def label(i):
    return "HK"[i % 2] + str(i // 2)


def name(S):
    return " ".join(sorted(map(label, S)))


def cases():
    pairs = [(0, 1), (6, 7), (0, -1), (4, 3), (8, 7), (2, 5), (6, 1), (0, -5), (12, 7)]
    res = set()
    for S in combinations(range(-6, 14), 6):
        if not all(set(S).intersection(p) for p in pairs):
            continue
        D = {0}
        for n in range(6):
            for i in S:
                if D.intersection(dirs(i)):
                    D.update(dirs(i))
        if not all(set(dirs(i)) <= D for i in S):
            continue
        res.add(min(S, tuple(sorted(7 - i for i in S)), key=name))
    return sorted(res, key=name)


def private(S):
    shared = lambda i: {0, 3, 6}.union(*(dirs(j) for j in S if i != j))
    return next((label(i) for i in S if len(set(dirs(i)) - shared(i)) >= 2), None)


def solve(S):
    S = [i for i in S if 0 <= i <= 7]
    M = [
        [
            Fraction(
                4
                if u == 2 * i or u == 2 * i - 1
                else 1
                if u == 2 * i + 1 or u == 2 * i - 2
                else 0
            )
            for u in S
        ]
        + [Fraction(b)]
        for i, b in enumerate((48, 12, -45, 12, 48))
    ]
    r = 0
    for j in range(len(S)):
        i = next((k for k in range(r, 5) if M[k][j]), None)
        if i == None:
            continue
        M[i], M[r] = M[r], M[i]
        M[r] = [x / M[r][j] for x in M[r]]
        for k in range(5):
            if k != r:
                M[k] = [x - M[k][j] * y for x, y in zip(M[k], M[r])]
        r += 1
    if any(row[-1] for row in M[r:]):
        return "impossible"
    if r < len(S):
        return "free"
    if any(x[-1].denominator != 1 for x in M):
        return "frac"
    return " ".join(str(row[-1]) for row in M[:r])
