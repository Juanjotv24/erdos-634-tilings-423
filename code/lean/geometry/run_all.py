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
checked = set()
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
    checked.add(name)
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
import sys
import graphlib

sys.dont_write_bytecode=True
sys.path.insert(0,str(root))
import make_logic, make_geo, grid_logic, grid_geo

def regenerate(prefix, raw, geo):
    count=[0,0,0]
    for u in raw.origins:
        _,ts,cs,pf=raw.read(u)
        count=[x+len(y) for x,y in zip(count,[ts[2:],cs,pf])]
        for label,fun in [('Logic',raw.logic),('Geo',geo.geometry)]:
            path=root/f'{prefix}{label}{u}.lean'
            if path.read_bytes()!=fun(u).encode():
                raise ValueError(path)
    print(prefix or 'Trap', len(raw.origins),'traces, tile records, clauses and RUP steps:',count,flush=True)

regenerate('',make_logic,make_geo)
regenerate('Grid',grid_logic,grid_geo)
audits={'Audit04':63,'Audit05':89,'Audit06':65}
graph={}
def require(name):
    if name in graph:
        return
    src=(root/(name+'.lean')).read_text(encoding='utf8')
    graph[name]=re.findall(r'^import (\w+)',src,re.M)
    for dep in graph[name]:
        require(dep)
for name in audits:
    require(name)

for name in graphlib.TopologicalSorter(graph).static_order():
    if name not in checked:
        check(name, audits.get(name, 0))
print("Offset audit passed (217 axiom reports).")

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
    print("Geometry audit passed (526 axiom reports including the real specialization).")
else:
    print("Use --project for the optional Mathlib bridge.")
