import FourBase

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
variable {v₀ : Pt}
def FourBaseBreak (u x : Int) : Prop :=
  ∃ n : Int, x = D*n ∧
    ((n ≤ u ∧ LengthSum n ∧ LengthSum (u-n)) ∨
     (u+64 ≤ n ∧ LengthSum (n-u-64) ∧ LengthSum (141-n)) ∨
     (∃ i : Int, 0 < i ∧ i < 4 ∧ n = u+16*i))

theorem four_base_break {u x : Int} (h : FourBaseBreak u x) : gridBasePoint u x = true := by
  obtain ⟨n,rfl,b⟩ := h
  have quot : D*n/D=n := by unfold D;omega
  simp only [gridBasePoint,quot,beq_self_eq_true,Bool.true_and]
  rcases b with ⟨e,l,r⟩|⟨e,l,r⟩|⟨i,lo,hi,eq⟩
  · rw [ite_eq_left e, (legal_iff _).mpr l, (legal_iff _).mpr r];rfl
  · rw [ite_eq_right (by omega), ite_eq_left e, (legal_iff _).mpr l, (legal_iff _).mpr r];rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),beq_iff_eq];omega


def FourEdgeTests (u : Nat) (x : Pt) : Prop :=
  (x.2=0 → gridBasePoint u x.1 = true) ∧
  (180*x.1-48*x.2=0 ∨ 180*141*D-180*x.1-93*x.2=0 → legPoint x.2 = true)

theorem four_legal_point (inside : Within v₀) (bd : FourEdgeTests u v₀) : gridAllowed u v₀ = true := by
  simp [gridAllowed]
  unfold Within at inside
  unfold FourEdgeTests at bd
  grind


def FourCuts (u : Nat) (K : R) (p : Point R) : Prop :=
  (p.2 = 0 → ∃ n : Int, (n:R)=(u:R)+16*p.1 ∧
    ((n ≤ u ∧ LengthSum n ∧ LengthSum (u-n)) ∨
     ((u:Int)+64 ≤ n ∧ LengthSum (n-u-64) ∧ LengthSum (141-n)) ∨
     (∃ i : Int, 0 < i ∧ i < 4 ∧ n = (u:Int)+16*i))) ∧
  (16*(u:R)+256*p.1+209*p.2=0 ∨ p.1+p.2=K →
    ∃ n : Int, (n:R)=4*p.2 ∧ LengthSum n ∧ LengthSum (192-n))

theorem four_edge_tests {x : Pt} {p : Point R} {K : R} (eq : (u:R)+16*K=141)
    (rd : Reads u x p) (cut : FourCuts u K p) : FourEdgeTests u x := by
  simp only [Reads,D] at rd
  constructor
  · intro zero
    have py : p.2=0 := by rw [zero] at rd;grind
    obtain ⟨n,h,b⟩ := cut.1 py
    apply four_base_break
    refine ⟨n,int_equal (R:=R) ?_,b⟩
    rw [Ring.intCast_mul];unfold D;grind
  intro hit
  have side : 16*(u:R)+256*p.1+209*p.2=0 ∨ p.1+p.2=K := by
    rcases hit with left|right
    · have e := congrArg (fun z : Int => (z:R)) left
      simp only [Ring.intCast_sub,Ring.intCast_mul] at e
      left; grind
    · have e := congrArg (fun z : Int => (z:R)) right
      simp only [Ring.intCast_sub,Ring.intCast_mul,D] at e
      right; grind
  obtain ⟨n,h,b⟩ := cut.2 side
  apply leg_break
  refine ⟨n,int_equal (R:=R) ?_,b⟩
  simp only [Ring.intCast_mul,D];grind


def FourBoundaryCuts (L : List (Tile R)) (u : Nat) (K : R) :=
  ∀ T ∈ L, ∀ f g h p q w, Marked T f g h p q w → FourCuts u K p

theorem four_read_edges {K : R} (til : Tiled L (u:R) K) (cuts : FourBoundaryCuts L u K)
    (yes : Seen L u a) (ne : a ≠ outer) : ∀ x ∈ verts a, FourEdgeTests u x := by
  rcases yes with h|⟨T,lt,f,g,h,p,q,w,m,_,r,s,t⟩
  · contradiction
  intro v hv
  simp [verts] at hv
  rcases hv with rfl|rfl|rfl
  · exact four_edge_tests til.base r (cuts T lt _ _ _ _ _ _ m)
  · exact four_edge_tests til.base s (cuts T lt _ _ _ _ _ _ m.cycle)
  exact four_edge_tests til.base t (cuts T lt _ _ _ _ _ _ m.cycle.cycle)


theorem four_boundary_cuts (til : Tiled L (u:R) K) (grid : GridH L 4) :
    FourBoundaryCuts L u K := by
  intro T lt f g h p q w m
  refine ⟨four_base_cuts til grid lt m,?_⟩
  let d := (64:R)⁻¹
  have e : 64*d=1 := Field.mul_inv_cancel (by grind)
  have size := til.base
  rintro (le|ri)
  · let J := 564*d
    have eq : 16*J=141 := by unfold J;grind
    have ff := flip_foot eq size (leg_foot e (show 0+16*J=141 by grind))
    have mult : 256*(skew R*p.2)=465*p.2 := by have := skew_eq R;grind
    have b : J-(K-p.1-skew R*p.2)-p.2=0 := by grind
    apply foot_cut til ff lt m
    all_goals simp only [FrameMap.after,baseReverse,legMap,b];grind
  apply foot_cut til (leg_foot e size) lt m
  all_goals simp only [legMap];grind

end Trace423
