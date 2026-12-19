import TargetTips

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
variable {v n : Point R} {A B C : Tile R}
variable {d i j l : Pt} {k b₁ b₂ : Int} {r : Point R}
variable {c : Anchor}

def ReplySign (c : Anchor) (v n : Point R) : Prop :=
  if c.last then 0 < Seam.det v n else Seam.det v n < 0

def Source (c : Anchor) (u : Nat) (T : Tile R) (cw : Bool) :=
  ∃ p v n, Reads u c.p p ∧ Along c v ∧ UnitDir v ∧ Tip T p v n ∧
    (if cw then ReplySign c v n else SourceSign c v n)

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem slope_third (m : Marked T f g h p q w) : 0 < slope h (diff w p) := by
  have x := m.first.2.2
  have y := m.third.1
  simp only [slope,diff,val] at x y ⊢;grind

theorem read_edge {cw : Bool}
    (m : Marked T f g h p q w) (o : if cw then orientR p q w < 0 else 0 < orientR p q w)
    (x : Reads u i p) (y : Reads u j q) (pos : 0<c.len)
    (normed : norm c.v=4*D*D) (atp : (if c.last then j else i)=c.p)
    (e : minus j i = mul c.len c.v) : Source c u T cw := by
  obtain ⟨v,rv⟩ := read_exists R c.v 0
  have unit := unit_read rv normed
  have mp := read_move x rv c.len
  rw [← e,show plus i (minus j i)=j by
    cases j;simp only [plus,minus,Prod.mk.injEq];grind] at mp
  have eq := point_unique y mp
  have gt : 0 < (c.len:R) := by
    apply Classical.byContradiction
    intro bad
    have := int_nonneg (k:= -c.len) (R:=R) (by rw [Ring.intCast_neg];grind)
    omega
  have sign (d : Point R) (a b z : Point R) (len : b=move a d (c.len:R)) :
      (0 < orientR a b z → 0 < Seam.det d (diff z a)) ∧
      (orientR a b z < 0 → Seam.det d (diff z a) < 0) := by
    have link : orientR a b z = Seam.det d (diff z a)*(c.len:R) := by
      rw [len];simp only [Seam.det,diff,orientR,move];grind
    constructor
    · intro h;exact positive_factor gt (by grind)
    intro h
    have := positive_factor (a:= -Seam.det d (diff z a)) gt (by grind)
    grind
  split at atp
  · rename_i last
    have rev : p=move q (back v) (c.len:R) := by
      rw [eq];cases p;simp only [move,back,Prod.mk.injEq];grind
    have a := ray_tip (n:=diff w q) (show Marked T g f h q (move q (back v) (c.len:R)) w by
      rw [← rev];exact m.cycle.flip) gt (slope_third m.cycle.flip)
    refine ⟨q,back v,diff w q,atp ▸ y,flip_along (.inl rv),flip_unit unit,a,?_⟩
    have s := sign _ _ _ w rev
    have neg : orientR q p w = -orientR p q w := by unfold orientR;grind
    simp only [ReplySign,SourceSign,ite_eq_left last]
    split <;> grind
  rename_i first
  have a := ray_tip (n:=diff w p) (show Marked T f g h p (move p v (c.len:R)) w by
    rw [← eq];exact m) gt (slope_third m)
  refine ⟨p,v,diff w p,atp ▸ x,.inl rv,unit,a,?_⟩
  have s := sign _ _ _ w eq
  simp only [ReplySign,SourceSign,ite_eq_right first]
  split <;> grind

theorem read_source {cw : Bool}
    (m : Marked T f g h p q w) (o : if cw then orientR p q w < 0 else 0 < orientR p q w)
    (x : Reads u a.1 p) (y : Reads u a.2.1 q) (z : Reads u a.2.2 w)
    (hit : touches a c = true) : Source c u T cw := by
  simp only [touches,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
  obtain ⟨⟨pos,normed⟩,found⟩ := hit
  obtain ⟨pair,mem,data⟩ := List.any_eq_true.mp found
  simp [pairs] at mem
  rcases mem with rfl|rfl|rfl
  · simp only [Bool.and_eq_true,beq_iff_eq] at data
    exact read_edge m o x y pos normed data.1 data.2
  · simp only [Bool.and_eq_true,beq_iff_eq] at data
    apply read_edge m.cycle _ y z pos normed data.1 data.2
    rw [show orientR q w p = orientR p q w by unfold orientR;grind]
    exact o
  simp only [Bool.and_eq_true,beq_iff_eq] at data
  apply read_edge m.cycle.cycle _ z x pos normed data.1 data.2
  rw [show orientR w p q=orientR p q w by unfold orientR;grind]
  exact o

end Trace423
