import MetricFree

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}

def A (R : Type) [Field R] (d : Lengths) := sq (d.a:R)
def B (R : Type) [Field R] (d : Lengths) := sq (d.b:R)
def C (R : Type) [Field R] (d : Lengths) := sq (d.c:R)

def Pair (x y a b : R) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def Sizes (d : Lengths) (p q w : Point R) : Prop :=
  let x := distance2 d p q
  let y := distance2 d p w
  let z := distance2 d q w
  (x = A R d ∧ Pair y z (B R d) (C R d)) ∨
  (x = B R d ∧ Pair y z (C R d) (A R d)) ∨
  (x = C R d ∧ Pair y z (A R d) (B R d))

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem choose_sizes (a : Shape d T) (lt : f ∈ T) (lu : g ∈ T) (ne : f ≠ g) :
    ∃ h w q p, Marked T f g h w q p ∧ Sizes d p q w := by
  obtain ⟨x,y,z,P,Q,U,m,ha,hb,hc⟩ := a
  have ha' := (distance_symm d U Q).trans ha
  have hb' := (distance_symm d P U).trans hb
  have hc' := (distance_symm d Q P).trans hc
  rw [m.faces] at lt lu
  rcases lt with rfl|rfl|rfl <;> rcases lu with rfl|rfl|rfl
  · contradiction
  · exact ⟨_,_,_,_,m,.inl ⟨ha',.inl ⟨hb,hc'⟩⟩⟩
  · exact ⟨_,_,_,_,m.flip,.inl ⟨ha,.inr ⟨hc',hb⟩⟩⟩
  · exact ⟨_,_,_,_,m.cycle.flip,.inr (.inl ⟨hb,.inr ⟨ha',hc⟩⟩)⟩
  · contradiction
  · exact ⟨_,_,_,_,m.cycle,.inr (.inl ⟨hb',.inl ⟨hc,ha'⟩⟩)⟩
  · exact ⟨_,_,_,_,m.cycle.cycle,.inr (.inr ⟨hc',.inl ⟨ha,hb'⟩⟩)⟩
  · exact ⟨_,_,_,_,m.cycle.cycle.flip,.inr (.inr ⟨hc,.inr ⟨hb',ha⟩⟩)⟩
  · contradiction

/-- A side traversal retaining its third vertex and the two other lengths. -/
structure AtSide (d : Lengths) (T : Tile R) (p v : Point R) (t : R)
    (w : Point R) (f g h : Face R) : Prop where
  marked : Marked T f g h w (move p v t) p
  sizes : Sizes d p (move p v t) w
  flat : slope f v = 0
  rise : 0 < slope f up
  inc : 0 < slope g v
  neg : slope h v < 0
  full : Full T p v t

theorem at_start (a : Shape d T) (ax : Axis v) (start : Start T p v) :
    ∃ t w f g h, AtSide d T p v t w f g h := by
  obtain ⟨rim,g,lg,gz,inc⟩ := start
  obtain ⟨f,lf,z,flat⟩ := rim.1
  have rise := Rim.rise (a.regular_one ax) (by simp : T ∈ [T]) rim f lf z flat
  have ne : f ≠ g := by intro eq; subst g; grind
  obtain ⟨h,w,q,u,m,len⟩ := choose_sizes a lf lg ne
  have same := first_vertex ax z flat rise gz inc m.third.2.1 m.third.2.2
  subst u
  obtain ⟨t,pos,eq,neg⟩ := other_vertex m ax flat rise inc
  subst q
  exact ⟨t,w,f,g,h,m,len,flat,rise,inc,neg,
    pos,m.cycle.closed_second,m.closed_second,⟨f,lf,z,flat⟩,
    ⟨h,(m.faces h).mpr (by simp),m.second.2.1,neg⟩,
    above_line a ax lf z flat rise⟩

theorem full_rim {t : R} (a : Full T p v t) : Rim T p v := by
  obtain ⟨s,u,hu,ok⟩ := a.above
  refine ⟨a.line,?_,s,u,hu,fun l hl => Std.le_of_lt (ok l hl)⟩
  intro l hl
  have le := a.left l hl
  have right := a.right l hl
  rw [travel] at right
  by_cases bad : slope l v < 0
  · have := OrderedRing.mul_pos (show 0 < -(slope l v) by grind) a.pos
    grind
  grind

theorem same_end {s t : R} (a : Full T p v s) (b : Full T p v t) : s = t := by
  have bound {x y : R} (first : Full T p v x) (second : Full T p v y) : y ≤ x := by
    obtain ⟨l,hl,z,neg⟩ := first.last
    have le := second.right l hl
    rw [travel] at z le
    by_cases bad : x < y
    · have := OrderedRing.mul_pos (show 0 < -(slope l v) by grind) (show 0 < y-x by grind)
      grind
    grind
  have := bound a b
  have := bound b a
  grind

end Seam
