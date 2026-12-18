"""Replay this evidence group using only the Python standard library."""

from pathlib import Path
import sys
import time

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parents[1] / "common")]
from replay import start

started = time.perf_counter()
start()
import witnesses, obstructions

witnesses.main()
for t in (20, 24):
    for ending in "ac":
        obstructions.test(t, ending)
print(f"Verified in {time.perf_counter()-started:.2f} seconds")
