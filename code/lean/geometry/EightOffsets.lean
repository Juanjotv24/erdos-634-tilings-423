import GridInitial
import GridLeft
import GridRight

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K : R}

/-- The 14 + 4 + 3 certificate groups cover precisely the rejection list
    used in the original reduction. -/
theorem all_grid_excluded (h : u ∈ Block.rejected) : gridExcluded u := by
  simp only [Block.rejected,List.mem_append] at h
  rcases h with (h|h)|h
  · exact initial_fourteen h
  · exact left_four h
  exact right_three h

/-- This conclusion applies at a selected origin, where the initial
    length 15 on the opposite bank is already ruled out. -/
theorem reject_grid (P : List (Tile R) → Prop) :
    Rejects P Block.rejected (fun M => GridH M 4) := by
  intro M J n i j l r _ til no _ _ base mem
  have pos := base.first
  exact exclude_grid (all_grid_excluded mem) til (by omega) no

/-- No external rejection argument is required. The result is existential
    in the selected directed reading of the base. -/
theorem eight_offsets (a : Dissection423 L K) :
    ∃ M u, AtOffset L M u ∧ GridH M 4 ∧ u ∈ [16,31,46,61,65,69,73,77] :=
  eight_if_grid_exclusions a (reject_grid _)

/-- Retain the local data, including the edge inventory and the bank
    condition, for any subsequent reasoning at the same origin. -/
theorem eight_selected (a : Dissection423 L K) :
    ∃ M J n i j l r, AtOffset L M (4*i+15*j) ∧
      Tiled M ((4*i+15*j:Nat):R) J ∧ NoFifteen M ∧ Selected M n J ∧
      Block.Base n i j l r ∧ j+r=3 ∧ 4 ≤ n ∧ n ≤ 5 ∧
      4*i+15*j ∈ [16,31,46,61,65,69,73,77] ∧ GridH M 4 := by
  obtain ⟨M,J,n,i,j,l,r,owner,til,no,sel,base,cnt,lo,hi,mem,grid⟩ := located_h4 a
  refine ⟨M,J,n,i,j,l,r,owner,til,no,sel,base,cnt,lo,hi,?_,grid⟩
  have pos := base.first
  have valid : 4*i+15*j ∉ Block.rejected := by
    intro bad
    exact exclude_grid (all_grid_excluded bad) til (by omega) no grid
  change 4*i+15*j ∈ Block.remaining
  rw [← Block.finite_checks.2.2.2]
  exact List.mem_filter.mpr ⟨mem,by simpa using valid⟩

end Trace423
