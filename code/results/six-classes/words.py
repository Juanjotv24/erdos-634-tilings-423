from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O")
steps = [
    (4, "B", "G", "a"),
    (15, "A", "G", "b"),
    (16, "A", "B", "c"),
    (16, "B", "A", "C"),
    (4, "G", "B", "x"),
    (15, "G", "A", "y"),
]
length = {s: l for l, i, j, s in steps}


def enumerate_words(u):
    def f(t, n, last, p):
        if t == u:
            if n == 3:
                yield p
            return
        for l, i, j, s in steps:
            if t + l > u or n + (l == 15) > 3:
                continue
            if (not t and i != "B") or last == i == "G":
                continue
            if t in (4, 8, 12) and i == "A" or t <= 50 and i == "G":
                continue
            yield from f(t + l, n + (l == 15), j, p + s)

    return list(f(0, 0, "", ""))


def beta(p):
    t = 0
    for s in p:
        if s in "xy":
            return t >= 64 and (t > 79 or not t % 4)
        t += length[s]
    return True


def transition(p):
    for i in range(1, len(p)):
        if p[i - 1] in "ab" and p[i] in "cC":
            if i == len(p) - 1:
                return False
            if p[i + 1] not in ("bc" if p[i] == "c" else "aC"):
                return False
    return True


def words(u):
    p = enumerate_words(u)
    q = list(filter(beta, p))
    assert all(not set("xy").intersection(w) for w in q)
    r = list(filter(transition, q))
    assert all(w[-1] in "ab" for w in r)
    return p, q, r
