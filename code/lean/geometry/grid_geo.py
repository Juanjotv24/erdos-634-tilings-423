from grid_hints import *

def geometry(u):
    ts,rows=info(u)
    points=',\n  '.join(['outer','outer']+[f"({a},{b},{c})" for a,b,c in ts[2:]])
    anchor=[]
    for row,h in zip(rows,hints(u),strict=True):
        if h is None:
            anchor.append("none")
            continue
        level,i,end,k=h
        assert level<99
        a,=[-i for i in row if i<0]
        _,_,_,p,d=next(t for t in support(ts[a]) if t[:2]==(i,end))
        anchor.append(f"some ⟨{p},{d},{str(end).lower()},{k}⟩")
    anchors=',\n  '.join(anchor)
    return f"""import GridLogic{u}
import GridClause

namespace Trace423.G{u}
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def triangles : List Tri := [
  {points}]

def lookup : Table := fun n => triangles[n]?.getD outer
def hints : List Hint := [
  {anchors}]

theorem excluded : gridExcluded {u} :=
  gridExclude lookup clauses hints unsat (by decide +kernel)

end Trace423.G{u}
"""
if __name__=="__main__":
    for u in origins:
        (root/f"GridGeo{u}.lean").write_bytes(geometry(u).encode())
