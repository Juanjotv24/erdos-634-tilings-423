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
import blocks, ends, sector, fourth_joint

blocks.checks()
ends.checks()
sector.checks()
fourth_joint.main()
import mutations  # Deliberate corruptions must be rejected.

print(f"Verified in {time.perf_counter()-started:.2f} seconds")
