from pathlib import Path
import sys

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parents[1] / "common")]
from replay import start, evidence

start()
import runpy

runpy.run_module("apex", run_name="__main__")
runpy.run_module("mixed", run_name="__main__")
runpy.run_module("corner", run_name="__main__")
runpy.run_module("later_corner", run_name="__main__")
runpy.run_module("mutations", run_name="__main__")
