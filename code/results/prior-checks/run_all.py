from pathlib import Path
import sys

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parents[1] / "common")]
from replay import start

start()
import runpy

for name in ["control", "tree"]:
    runpy.run_module(name, run_name="__main__")
