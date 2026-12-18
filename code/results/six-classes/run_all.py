from pathlib import Path
import sys

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parents[1] / "common")]
from replay import start, evidence

start()
import runpy

sys.path.append(str(here.parent / "apex-corners"))
from replay import verify_manifest

verify_manifest(here.parent / "apex-corners")
runpy.run_module("first_six", run_name="__main__")
runpy.run_module("branches", run_name="__main__")
