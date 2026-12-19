"""Translate the archived JSON integer arrays to explicit Lean expressions."""
import gzip, json, pathlib
root = pathlib.Path(__file__).resolve().parent
def read(u):
    f = root.parents[2]/"certificates"/"forced-block"/files[u]
    with gzip.open(f, "rt", encoding="utf8") as src:
        return json.load(src)
files = {4: "ct4.cert.gz", 8: "ct8.cert.gz", 19: "ct19.cert.gz", 23: "ct23.cert.gz", 24: "cp24.cert.gz", 28: "ct28.cert.gz", 34: "ct34.cert.gz", 38: "cp38.cert.gz", 39: "cp39.cert.gz", 43: "ct43.cert.gz", 49: "ct49.cert.gz", 53: "cp53.cert.gz", 54: "cp54.cert.gz", 58: "ct58.cert.gz", 12: "cizq12.cert.gz", 27: "cizq27.cert.gz", 42: "cizq42.cert.gz", 57: "cizq57.cert.gz", 20: "cder20.cert.gz", 35: "cder35.cert.gz", 50: "cder50.cert.gz"}
origins = list(files)
def logic(u):
    D, m, c, proof = read(u)
    lines = []
    for step, (row, hints) in enumerate(proof):
        n = len(c)+step
        if not all(type(j) is int and 0<=j<n for j in hints):
            raise ValueError("unavailable clause index")
        lines.append(f"({row}, {[n-1-i for i in hints]})")
    formula = ",\n  ".join(map(str,c))
    steps = ",\n  ".join(lines)
    return f"""import RUP423

namespace Trace423.G{u}
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def clauses : Formula := [
  {formula}]

def trace : Proof := [
  {steps}]

theorem unsat : Unsat clauses :=
  replay clauses trace (by decide +kernel)

end Trace423.G{u}
"""
if __name__=="__main__":
    for u in origins:
        (root/f"GridLogic{u}.lean").write_bytes(logic(u).encode())
