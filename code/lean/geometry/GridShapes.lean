import MetricFree

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}

/-- Both grid placements satisfy the same SSS specification,
    at arbitrary offsets, without direction restrictions on other tiles. -/
theorem direct_shape (d : Lengths) (x y : R) : Shape d (direct x y) := by
  refine ⟨⟨-1,-1,x+y+1⟩,⟨0,1,-y⟩,⟨1,0,-x⟩,
    (x,y),(x,y+1),(x+1,y),⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro l
    simp only [direct,List.mem_cons,List.not_mem_nil]
    grind
  all_goals
    have := OrderedRing.zero_lt_one (R:=R)
    simp only [val,distance2,sq] <;> grind

theorem inverse_shape (d : Lengths) (x y : R) : Shape d (inverse x y) := by
  refine ⟨⟨1,1,-(x+y+1)⟩,⟨0,-1,y+1⟩,⟨-1,0,x+1⟩,
    (x+1,y+1),(x+1,y),(x,y+1),⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro l
    simp only [inverse,List.mem_cons,List.not_mem_nil]
    grind
  all_goals
    have := OrderedRing.zero_lt_one (R:=R)
    simp only [val,distance2,sq] <;> grind

theorem grid_shape (d : Lengths) {k : Nat} (grid : Grid k T) : Shape d T := by
  obtain ⟨i,j,⟨_,rfl⟩|⟨_,rfl⟩⟩ := grid
  · exact direct_shape d _ _
  · exact inverse_shape d _ _

end Seam
