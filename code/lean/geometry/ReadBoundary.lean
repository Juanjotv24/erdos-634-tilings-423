import ReadBank

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K : R} {p : Point R} {x : Pt}

theorem int_nonneg {k : Int} (h : 0 ≤ (k:R)) : 0 ≤ k := by
  cases k with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n =>
    have e : Int.negSucc n = -((n+1:Nat):Int) := by omega
    rw [e,Ring.intCast_neg,Ring.intCast_natCast] at h
    have := cast_less (R:=R) (show 0<n+1 by omega)
    grind

def Within (x : Pt) :=
  0 ≤ x.2 ∧ 0 ≤ 180*x.1-48*x.2 ∧ 0 ≤ 180*141*D-180*x.1-93*x.2

theorem within (til : Tiled L (u:R) K) (target : Target (u:R) K p)
    (rd : Reads u x p) : Within x := by
  have eq := til.base
  unfold Target at target
  unfold Reads at rd
  unfold Within
  refine ⟨int_nonneg (R:=R) ?_,int_nonneg (R:=R) ?_,int_nonneg (R:=R) ?_⟩
  all_goals
    simp only [D,Ring.intCast_sub,Ring.intCast_mul] at *
    grind

def EdgeTests (u : Nat) (x : Pt) : Prop :=
  (x.2=0 → basePoint u x.1 = true) ∧
  (180*x.1-48*x.2=0 ∨ 180*141*D-180*x.1-93*x.2=0 → legPoint x.2 = true)

theorem legal_point (inside : Within x) (bd : EdgeTests u x) : allowed u x = true := by
  simp [allowed]
  unfold Within at inside
  unfold EdgeTests at bd
  grind

theorem in_target (til : Tiled L (u:R) K) (yes : Seen L u a)
    (ne : a ≠ outer) : ∀ x ∈ verts a, Within x := by
  rcases yes with h|⟨T,lt,f,g,h,p,q,w,m,_,r,s,t⟩
  · contradiction
  intro v hv
  simp [verts] at hv
  rcases hv with rfl|rfl|rfl
  · exact within til (til.inside T lt _ m.cycle.cycle.closed_second) r
  · exact within til (til.inside T lt _ m.closed_second) s
  exact within til (til.inside T lt _ m.cycle.closed_second) t

end Trace423
