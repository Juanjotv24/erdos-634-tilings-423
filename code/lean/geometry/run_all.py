"""Rebuild from source. No solver, downloads or generated proofs required."""
from pathlib import Path
import argparse
import hashlib
import os
import re
import subprocess

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--project", type=Path, help="Optional path to the built Lean project for the real specializations")
args = parser.parse_args()
build = root / ".build"
build.mkdir(exist_ok=True)
for row in (root/"SHA256.txt").read_text(encoding="ascii").splitlines():
    expected, filename = row.split("  ", 1)
    if hashlib.sha256((root/filename).read_bytes()).hexdigest() != expected:
        raise ValueError(filename)
paths = [build]
def check(name, count=0):
    source = name + ".lean"
    out = subprocess.run(["lean", "-o", str(build/(name+".olean")), source],
                         cwd=root, env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths))),
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
    print(out.stdout, end="", flush=True)
    out.check_returncode()
    if "sorryAx" in out.stdout or "warning:" in out.stdout:
        raise ValueError(source)
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    reports = re.findall(pattern, out.stdout)
    if len(reports) != count or len(set(k for k,_ in reports)) != count:
        raise ValueError("Unexpected report count in " + source)
    for k,items in reports:
        if {s.strip() for s in items.split(",") if s.strip()} - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(k)
    print("OK", source, flush=True)

for module in ["Banks","Descent","GeoGerms","PolyEdges","EdgeCover","EdgeEnds","FullSide","EdgeWalk","BankGeometry","GridFrame","PolyDescent","TriangleCover","GridTiles","GridSupply","ConcreteRows","Exhaustion"]:
    check(module)
check("AuditGeometry", 82)
for module in ["Oblique","TileShape","SupportLine","WholeEdge","MetricFree","GridShapes","UnitCheck","PlaneBridge"]:
    check(module)
check("AuditMetric", 40)
for module in ["VertexData","GapContact","ThirdVertex","Orientation","RowLift","FamilyShape","GapWedge","GapCases","WideBank","AngleFree","Region","Normalize","GeometricGrid"]:
    check(module)
check("AuditAngles", 51)
for module in ["BoundaryWalk","Peel","NormalRay","Longest","Transpose","BoundaryEnds","FanContact","FanStep","FanAlgebra","FanChoice","FanIntegers","FanTermination","Rigidity"]:
    check(module)
check("AuditBoundary", 53)
check("GridExistence", 10)
for module in ["Selection", "Growth", "Origins", "BlockGate", "BlockDirection", "BlockSSS",
               "BlockScene", "BlockDiagonal", "BlockStep", "BlockRoof", "BlockBank",
               "BlockStop", "Block423"]:
    check(module)
check("AuditBlock", 56)
check("MinimumClasses", 5)
print("Core audit passed (297 axiom reports).")
if args.project:
    project = args.project.resolve()
    lib = project / ".lake/build/lib/lean"
    if not (lib/"Erdos634/ShortLengths.olean").exists():
        raise ValueError("First run lake build in the supplied project")
    paths.append(lib)
    paths.extend(sorted((project/".lake/packages").glob("*/.lake/build/lib/lean")))
    check("RealRows", 2)
    check("RealGrid", 1)
    check("RealMetricFree", 2)
    check("RealAngles", 4)
    check("RealRigidity", 3)
    print("Geometry audit passed (309 axiom reports including the real specialization).")
else:
    print("Use --project for the optional Mathlib bridge.")
