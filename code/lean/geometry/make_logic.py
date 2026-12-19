"""Translate the archived JSON integer arrays to explicit Lean expressions."""
import gzip, json, pathlib
root = pathlib.Path(__file__).resolve().parent
def read(u):
    f, = (root.parents[2]/"certificates"/"forced-block").glob(f"c?{100+u}.cert.gz")
    with gzip.open(f, "rt", encoding="utf8") as src:
        return json.load(src)
origins = [4,8,12,19,23,27,34,38,42,49,53,57,61]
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

namespace Trace423.U{u}
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def clauses : Formula := [
  {formula}]

def trace : Proof := [
  {steps}]

theorem unsat : Unsat clauses :=
  replay clauses trace (by decide +kernel)

end Trace423.U{u}
"""
if __name__=="__main__":
    for u in origins:
        (root/f"Logic{u}.lean").write_bytes(logic(u).encode())
