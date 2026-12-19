import CertifiedBlock
import LegCuts

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
def Separated (L : List (Tile R)) (u : Nat) :=
  ∀ a b, Seen L u a → Seen L u b → clash a b = false

def Responds (L : List (Tile R)) (u : Nat) :=
  ∀ a w, Seen L u a → active a w = true → ∃ b ∈ replies w, b ≠ outer ∧ Seen L u b

theorem with_cuts (til : Tiled L (u:R) K) (trap : Trap L 5 1 0)
    (sep : Separated L u) (resp : Responds L u) : LocalLaws L u K :=
  ⟨boundary_cuts til trap,sep,resp⟩

end Trace423
