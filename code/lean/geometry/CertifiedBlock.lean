import Thirteen
import ReadLengths

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

/-- The remaining geometric obligations for an actual list in the selected
    chart. There is no premise here asserting the exclusion of any origin. -/
structure LocalLaws (L : List (Tile R)) (u : Nat) (K : R) : Prop where
  edges : BoundaryCuts L u K
  separation : ∀ a b, Seen L u a → Seen L u b → clash a b = false
  response : ∀ a w, Seen L u a → active a w = true →
    ∃ b ∈ replies w, b ≠ outer ∧ Seen L u b

theorem no_trap {K : R} (orig : u ∈ Block.trapezoids) (til : Tiled L (u:R) K)
    (no : NoFifteen L) (laws : LocalLaws L u K) : ¬ Trap L 5 1 0 := by
  intro trap
  have pos : 0 < u := by simp [Block.trapezoids] at orig; omega
  have pu : 0 < (u:R) := by simpa only [Semiring.natCast_zero] using cast_less (R:=R) pos
  apply all_excluded orig (Seen L u)
  refine ⟨fun _ _ => orient,seeds trap u,opposite_read til pu no trap.1,?_,
    laws.separation,laws.response⟩
  intro a yes ne
  exact List.all_eq_true.mpr (fun x mem =>
    legal_point (in_target til yes ne x mem) (read_edges til laws.edges yes ne x mem))

def LocalGeometry (P : List (Tile R) → Prop) : Prop :=
  ∀ M (u : Nat) K, P M → Tiled M (u:R) K → NoFifteen M →
    u ∈ Block.trapezoids → Trap M 5 1 0 → LocalLaws M u K

theorem reject {P : List (Tile R) → Prop} (localGeo : LocalGeometry P) :
    Rejects P Block.trapezoids (fun M => Trap M 5 1 0) := by
  intro M K n p q h t pm til no _ _ _ orig trap
  exact no_trap orig til no (localGeo M _ K pm til no orig trap) trap

/-- Conditional only on the explicit local interface above. -/
theorem h4 {K : R} (a : Dissection423 L K) (localGeo : LocalGeometry (Rechart L)) :
    ∃ M, Rechart L M ∧ GridH M 4 :=
  block_from_tiling a (reject localGeo)

end Trace423
