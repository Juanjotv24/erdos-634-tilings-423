from pathlib import Path
import sys

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parents[1] / "common")]
from replay import start, evidence

start()

import template, validate, family, rhombus, check_rhombus, strips, check_strips


def check_disjoint(tiles):
    boxes = []
    for i, tri in enumerate(tiles):
        x, y = zip(*tri)
        boxes.append((min(x), max(x), min(y), max(y), i))
    open_boxes = []

    def ccw(v):
        a, b, c = v
        return (a, b, c) if check_strips.det(a, b, c) > 0 else (a, c, b)

    for x, X, y, Y, i in sorted(boxes):
        open_boxes = [s for s in open_boxes if s[0] > x]
        for _, b, t, j in open_boxes:
            if b < Y and y < t:
                assert check_strips.disjoint(ccw(tiles[i]), ccw(tiles[j]))
        open_boxes.append((X, y, Y, i))


def witness(seq, scale=16):
    return {"scale": scale, "tiles": seq}


initial = template.original()
swapped = witness(template.build({"L_0_11", "R_0_10"}))
for obj in (initial, swapped):
    print("Apex", validate.test(obj), flush=True)


def canon(obj):
    return {frozenset(map(tuple, t)) for t in obj["tiles"]}


for f in range(2, 7):
    obj = family.generate(f)
    check_disjoint(obj["tiles"])
    if f == 4:
        assert canon(obj) == canon(swapped)
    print("Family", f, len(obj["tiles"]), flush=True)
for name, obj in rhombus.variants():
    check_rhombus.check(obj, name)
check_strips.check(initial, 4)
for name, tiles in strips.models():
    if name.startswith("T"):
        full = check_strips.check(witness(tiles), int(name[1:]))
    else:
        assert len(tiles) == 381
        check_strips.crop(full, witness(tiles))
