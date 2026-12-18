"""Replay this evidence group using only the Python standard library."""

from pathlib import Path
import sys
import time

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parents[1] / "common")]
from replay import start

t = time.perf_counter()
start()
import trees, combine

combine.main(trees.main())
print(f"Verified in {time.perf_counter()-t:.2f} seconds")
