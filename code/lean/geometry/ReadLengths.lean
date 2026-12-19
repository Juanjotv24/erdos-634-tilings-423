import ReadBoundary

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

/-- A physical distance assembled from the three available lengths. -/
def LengthSum (n : Int) := ∃ i j k : Nat, n = 4*(i:Int)+15*(j:Int)+16*(k:Int)

theorem legal_iff (n : Int) : legal n = true ↔ LengthSum n := by
  simp only [legal,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨((n-15*((-n)%4))/4).toNat,((-n)%4).toNat,0,?_⟩
    omega
  · rintro ⟨i,j,k,rfl⟩
    have alt : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
    rcases alt with rfl|rfl|rfl|ge <;> omega

def BaseBreak (u x : Int) : Prop :=
  ∃ n : Int, x = D*n ∧
    ((n ≤ u ∧ LengthSum n ∧ LengthSum (u-n)) ∨
     (u+80 ≤ n ∧ LengthSum (n-u-80) ∧ LengthSum (141-n)) ∨
     (∃ i : Int, 0 < i ∧ i < 5 ∧ n = u+16*i))

def LegBreak (y : Int) : Prop :=
  ∃ n : Int, 16*y=15*D*n ∧ LengthSum n ∧ LengthSum (192-n)

theorem base_break {u x : Int} (h : BaseBreak u x) : basePoint u x = true := by
  obtain ⟨n,rfl,b⟩ := h
  have quot : D*n/D=n := by unfold D;omega
  simp only [basePoint,quot,beq_self_eq_true,Bool.true_and]
  rcases b with ⟨e,l,r⟩|⟨e,l,r⟩|⟨i,lo,hi,eq⟩
  · rw [ite_eq_left e, (legal_iff _).mpr l, (legal_iff _).mpr r];rfl
  · rw [ite_eq_right (by omega), ite_eq_left e, (legal_iff _).mpr l, (legal_iff _).mpr r];rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),beq_iff_eq];omega

theorem leg_break {y : Int} (h : LegBreak y) : legPoint y = true := by
  obtain ⟨n,e,l,r⟩ := h
  have quot : 16*y/(15*D)=n := by unfold D at *;omega
  unfold legPoint
  dsimp only
  rw [quot,e, (legal_iff _).mpr l, (legal_iff _).mpr r]
  simp

/-- Breakpoints stated entirely in the original chart. -/
def Cuts (u : Nat) (K : R) (p : Point R) : Prop :=
  (p.2 = 0 → ∃ n : Int, (n:R)=(u:R)+16*p.1 ∧
    ((n ≤ u ∧ LengthSum n ∧ LengthSum (u-n)) ∨
     ((u:Int)+80 ≤ n ∧ LengthSum (n-u-80) ∧ LengthSum (141-n)) ∨
     (∃ i : Int, 0 < i ∧ i < 5 ∧ n = (u:Int)+16*i))) ∧
  (16*(u:R)+256*p.1+209*p.2=0 ∨ p.1+p.2=K →
    ∃ n : Int, (n:R)=4*p.2 ∧ LengthSum n ∧ LengthSum (192-n))

theorem int_equal {j k : Int} (h : (j:R)=(k:R)) : j=k := by
  have a : 0 ≤ j-k := int_nonneg (R:=R) (by rw [Ring.intCast_sub,h];grind)
  have b : 0 ≤ k-j := int_nonneg (R:=R) (by rw [Ring.intCast_sub,h];grind)
  omega

theorem edge_tests {x : Pt} {p : Point R} {K : R} (eq : (u:R)+16*K=141)
    (rd : Reads u x p) (cut : Cuts u K p) : EdgeTests u x := by
  simp only [Reads,D] at rd
  constructor
  · intro zero
    have py : p.2=0 := by rw [zero] at rd;grind
    obtain ⟨n,h,b⟩ := cut.1 py
    apply base_break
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


def BoundaryCuts (L : List (Tile R)) (u : Nat) (K : R) :=
  ∀ T ∈ L, ∀ f g h p q w, Marked T f g h p q w → Cuts u K p

theorem read_edges {K : R} (til : Tiled L (u:R) K) (cuts : BoundaryCuts L u K)
    (yes : Seen L u a) (ne : a ≠ outer) : ∀ x ∈ verts a, EdgeTests u x := by
  rcases yes with h|⟨T,lt,f,g,h,p,q,w,m,_,r,s,t⟩
  · contradiction
  intro v hv
  simp [verts] at hv
  rcases hv with rfl|rfl|rfl
  · exact edge_tests til.base r (cuts T lt _ _ _ _ _ _ m)
  · exact edge_tests til.base s (cuts T lt _ _ _ _ _ _ m.cycle)
  exact edge_tests til.base t (cuts T lt _ _ _ _ _ _ m.cycle.cycle)

end Trace423
