import TileShape

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}

def blend (p q : Point R) (t : R) : Point R :=
  ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem blend_val (l : Face R) (p q : Point R) (t : R) :
    val l (blend p q t) = (1-t)*val l p + t*val l q := by
  simp only [blend,val]
  grind

theorem Shape.solid (a : Shape d T) : ∃ w, Inside T w := by
  obtain ⟨x,y,z,P,Q,U,m,_⟩ := a
  obtain ⟨t,pt,lt⟩ := smaller (OrderedRing.zero_lt_one (R:=R))
  have pos : 0 < 1-t := by grind
  refine ⟨blend (blend P Q t) U t,?_⟩
  intro l hl
  rw [blend_val,blend_val]
  rcases (m.faces l).mp hl with rfl|rfl|rfl
  · rw [m.second.2.2,m.third.2.1]
    have := OrderedRing.mul_pos pos (OrderedRing.mul_pos pos m.first.1)
    grind
  · rw [m.first.2.1,m.third.2.2]
    have := OrderedRing.mul_pos pos (OrderedRing.mul_pos pt m.second.1)
    grind
  · rw [m.first.2.2,m.second.2.1]
    have := OrderedRing.mul_pos pt m.third.1
    grind

def Axis (v : Point R) := v = horizontal ∨ v = diagonal

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem coordinates (ax : Axis v) (p q : Point R) :
    ∃ s t : R, q = move (move p v s) up t := by
  rcases ax with rfl|rfl
  · refine ⟨q.1-p.1,q.2-p.2,?_⟩
    cases q
    simp only [move,horizontal,up,Prod.mk.injEq]
    grind
  · refine ⟨p.1-q.1,q.1+q.2-p.1-p.2,?_⟩
    cases q
    simp only [move,diagonal,up,Prod.mk.injEq]
    grind

theorem zero_right {a b : R} (ha : 0 < a) (eq : a*b = 0) : b = 0 := by
  by_cases neg : b < 0
  · have := OrderedRing.mul_pos ha (show 0 < -b by grind)
    grind
  by_cases pos : 0 < b
  · have := OrderedRing.mul_pos ha pos
    grind
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem chart_value (ax : Axis v) (z : val f p = 0) (flat : slope f v = 0)
    (q : Point R) : ∃ s t : R, q = move (move p v s) up t ∧ val f q = slope f up*t := by
  obtain ⟨s,t,eq⟩ := coordinates ax p q
  exact ⟨s,t,eq,by rw [eq,travel,travel,z,flat];grind⟩

theorem on_line (ax : Axis v) (z : val f p = 0) (flat : slope f v = 0)
    (rise : 0 < slope f up) (qz : val f q = 0) :
    ∃ s : R, q = move p v s := by
  obtain ⟨s,t,eq,he⟩ := chart_value ax z flat q
  have zero := zero_right rise (he.symm.trans qz)
  refine ⟨s,?_⟩
  rw [eq,zero]
  simp only [move,Prod.mk.injEq]
  grind

theorem above_line (a : Shape d T) (ax : Axis v) (lt : f ∈ T)
    (z : val f p = 0) (flat : slope f v = 0) (rise : 0 < slope f up) :
    ∃ s t : R, 0 < t ∧ Inside T (move (move p v s) up t) := by
  obtain ⟨w,ok⟩ := a.solid
  obtain ⟨s,t,eq,he⟩ := chart_value ax z flat w
  have gt := ok f lt
  rw [he] at gt
  exact ⟨s,t,positive_factor rise (by grind),eq ▸ ok⟩

end Seam
