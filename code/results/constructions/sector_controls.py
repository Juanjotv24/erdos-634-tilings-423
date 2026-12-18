"""Check the sector predictions against actual boundary words.

The caller reconstructs the oriented words from the verified geometry.
Each entry records the length and the angle at the start of the edge.
"""
from collections import Counter


def apex(word):
    counts = Counter()
    for length, angle in word:
        if angle != "alpha" or length not in (15, 16):
            raise ValueError("Irregular apex step before the fourth occurrence")
        counts[length] += 1
        if counts[length] == 4:
            if sum(counts.values()) < 4:
                raise ValueError("Insufficient regular steps")
            return
    raise ValueError("Incomplete apex word")


def corner(word):
    distance = 0
    for length, angle in word:
        if distance > 50:
            return
        if distance == 0 and angle != "beta":
            raise ValueError("Wrong corner angle")
        if angle == "gamma":
            raise ValueError("Early gamma start")
        if distance in (4, 8, 12) and angle == "alpha" and length in (15, 16):
            raise ValueError("Forbidden alpha start")
        distance += length
    if distance <= 50:
        raise ValueError("Incomplete corner word")


def check(m, word, O, B, A):
    for end in (O, B):
        apex(word(A, end))
    for start, end in ((O, B), (O, A), (B, O), (B, A)):
        corner(word(start, end))
    if m == 19:
        prefix = [length for length, _ in word(O, B)[:11]]
        if prefix != [4] * 4 + [15] * 3 + [16] * 4:
            raise ValueError("Unexpected prefix at 61")
    print(f"T{m}: L01, L02, L03 and B12 verified on all six directed rays")


def mutations():
    cases = [
        (apex, [(16, "alpha")] * 3 + [(4, "beta")]),
        (apex, [(16, "alpha"), (15, "alpha")] * 3 + [(4, "beta")]),
        (corner, [(16, "beta")] * 3 + [(15, "gamma")]),
        (corner, [(4, "beta")] + [(16, "alpha")] * 4),
    ]
    for test, word in cases:
        try:
            test(word)
        except ValueError:
            continue
        raise AssertionError("Invalid boundary word accepted")
