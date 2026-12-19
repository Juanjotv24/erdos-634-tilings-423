import TriangleCover

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

variable {L : List (Tile R)} {x y t : R}

/-- The two triangles of a unit cell in oblique coordinates.
    direct occupies its lower left half, inverse its upper right half. -/
def direct (x y : R) : Tile R :=
  [⟨1,0,-x⟩,⟨0,1,-y⟩,⟨-1,-1,x+y+1⟩]
def inverse (x y : R) : Tile R :=
  [⟨-1,0,x+1⟩,⟨0,-1,y+1⟩,⟨1,1,-(x+y+1)⟩]

theorem direct_support (tile : direct x y ∈ L) (lo : 0 ≤ t) (hi : t < 1) :
    Support L (x+1-t,y+t) diagonal := by
  obtain ⟨s,hs,small⟩ := smaller (show 0 < 1-t by grind)
  obtain ⟨h,hh,tiny⟩ := smaller hs
  refine ⟨direct x y,tile,1-t,s,h,by grind,hh,?_,?_,?_,⟨-1,-1,x+y+1⟩,by simp [direct],?_,?_⟩
  all_goals simp only [Closed,Inside,direct,List.forall_mem_cons,
    val,slope,move,diagonal,down] <;> grind

theorem inverse_support (tile : inverse x y ∈ L) (lo : 0 ≤ t) (hi : t < 1) :
    Support L (x+t,y+1) horizontal := by
  obtain ⟨s,hs,small⟩ := smaller (show 0 < 1-t by grind)
  obtain ⟨h,hh,tiny⟩ := smaller hs
  refine ⟨inverse x y,tile,1-t,s,h,by grind,hh,?_,?_,?_,⟨0,-1,y+1⟩,by simp [inverse],?_,?_⟩
  all_goals simp only [Closed,Inside,inverse,List.forall_mem_cons,
    val,slope,move,horizontal,down] <;> grind

end Seam
