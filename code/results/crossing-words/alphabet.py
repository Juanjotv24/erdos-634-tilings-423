from collections import defaultdict, Counter

vals = dict(zip("axbycC", (4, 4, 15, 15, 16, 16)))


def words(n, bs, old="X", pre=""):
    if n == 0:
        if not bs and (not ("b" in pre or "y" in pre) or old != "G"):
            yield pre
        return
    for k, l, w, e in [
        ("a", 4, "B", "G"),
        ("x", 4, "G", "B"),
        ("b", 15, "A", "G"),
        ("y", 15, "G", "A"),
        ("c", 16, "A", "B"),
        ("C", 16, "B", "A"),
    ]:
        if old == "X" and w != "B" or old == w == "G" or n < l or not bs and l == 15:
            continue
        yield from words(n - l, bs - (l == 15), e, pre + k)


def start_of_b(w):
    t = 0
    for c in w:
        if c in "by":
            return t
        t += vals[c]
    return 0


def group_words():
    R = defaultdict(list)
    for n in (60, 75):
        for w in words(n, n == 75):
            t = start_of_b(w)
            if t == 60:
                continue
            R[t].append(w)
    return R


if __name__ == "__main__":
    for t, L in sorted(group_words().items()):
        print(t, len(L))
        open("w%d.txt" % t, "w").write("\n".join(L) + "\n")
