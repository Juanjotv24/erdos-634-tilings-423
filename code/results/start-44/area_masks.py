from gaps import *
from areas44 import faces_of
import collections


def reduce_sets():
    pairs = [groups(L(i) if i in cuts else wall(i)) for i in cuts + [16, 31, 46]]
    counts = collections.Counter()
    results = {}
    for bits in product(range(2), repeat=12):
        T = [p[i] for p, i in zip(pairs, bits)]
        if any(v.overlap(a, b) for a, b in combinations(T, 2)):
            counts["overlap"] += 1
            continue
        data = tuple(sorted(q for q, r in faces_of([a.v for a in list(seed) + T], D)))
        counts[data] += 1
        results["".join(map(str, bits))] = data
    print(counts.most_common(10))
    return results


if __name__ == "__main__":
    reduce_sets()
