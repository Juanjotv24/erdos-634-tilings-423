import TrapezoidBlock

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K : R}

/-- The origin, the three 15-edges, and the block are witnessed in the
    same selected chart. No H(4) position certificates are used here. -/
theorem located_h4 (a : Dissection423 L K) :
    ∃ M J n i j l r, AtOffset L M (4*i+15*j) ∧
      Tiled M ((4*i+15*j:Nat):R) J ∧ NoFifteen M ∧ Selected M n J ∧
      Block.Base n i j l r ∧ j+r=3 ∧ 4 ≤ n ∧ n ≤ 5 ∧
      4*i+15*j ∈ Block.starts 8 ∧ GridH M 4 := by
  obtain ⟨M,J,n,i,j,l,r,owner,til,no,scene,sel,base,cnt⟩ := selected_from_tiling a
  obtain ⟨_,lo,hi,_⟩ := inventory423 scene sel base
  have grid := forcedH4 scene sel base (fun mem => trapezoid_exclusion mem til no)
  refine ⟨M,J,n,i,j,l,r,offset a owner til,til,no,sel,base,cnt,lo,hi,?_,grid⟩
  obtain ⟨_,first,last,metric⟩ := base
  exact Block.member first (by omega) (by omega) (by omega)

theorem at_one_of_29 (a : Dissection423 L K) :
    ∃ M u, AtOffset L M u ∧ GridH M 4 ∧
      u ∈ [4,8,12,16,19,20,23,24,27,28,31,34,35,38,39,42,43,46,49,50,53,54,57,58,61,65,69,73,77] := by
  obtain ⟨M,_,_,i,j,_,_,atU,_,_,_,_,_,_,_,mem,grid⟩ := located_h4 a
  have table : (Block.starts 8).all (fun u =>
      [4,8,12,16,19,20,23,24,27,28,31,34,35,38,39,42,43,46,49,50,53,54,57,58,61,65,69,73,77].contains u) = true := by
    decide +kernel
  exact ⟨M,4*i+15*j,atU,grid,by simpa using List.all_eq_true.mp table _ mem⟩

/-- Only the separate 21 exclusions for H(4) offsets remain as input
    for the eight-offset result. -/
theorem eight_if_grid_exclusions (a : Dissection423 L K)
    (gridCases : Rejects (Rechart L) Block.rejected (fun M => GridH M 4)) :
    ∃ M u, AtOffset L M u ∧ GridH M 4 ∧ u ∈ [16,31,46,61,65,69,73,77] :=
  origins_from_tiling a (all_rejections _) gridCases

end Trace423
