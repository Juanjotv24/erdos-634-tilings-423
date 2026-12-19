import SupportLine

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}

theorem Shape.regular_one (a : Shape d T) (ax : Axis v) : Regular [T] v := by
  intro U hu l hl flat
  simp only [List.mem_singleton] at hu
  subst U
  have := a.normal l hl
  rcases ax with rfl|rfl <;> simp only [slope,up,horizontal,diagonal] at flat ⊢ <;> grind

/-- Two active faces, one flat and one increasing, identify a vertex. -/
theorem first_vertex (ax : Axis v) (z : val f p = 0) (flat : slope f v = 0)
    (rise : 0 < slope f up) (gz : val g p = 0) (inc : 0 < slope g v)
    (fu : val f u = 0) (gu : val g u = 0) : u = p := by
  obtain ⟨s,eq⟩ := on_line ax z flat rise fu
  rw [eq,travel,gz] at gu
  have zero := zero_right inc (show slope g v*s = 0 by grind)
  rw [eq,zero]
  cases p
  simp only [move,Prod.mk.injEq]
  grind

/-- The vertex opposite the increasing face is ahead. The remaining
    face strictly decreases to zero there, certifying termination. -/
theorem other_vertex {w : Point R} (m : Marked T f g h w q p)
    (ax : Axis v) (flat : slope f v = 0) (rise : 0 < slope f up)
    (inc : 0 < slope g v) :
    ∃ t : R, 0 < t ∧ q = move p v t ∧ slope h v < 0 := by
  obtain ⟨t,eq⟩ := on_line ax m.third.2.1 flat rise m.second.2.2
  have gq := m.second.1
  rw [eq,travel,m.third.2.2] at gq
  have pos : 0 < t := positive_factor inc (by grind)
  have last := m.second.2.1
  rw [eq,travel] at last
  have hp := m.third.1
  have := positive_factor (a := -(slope h v)) pos (by grind)
  exact ⟨t,pos,eq,by grind⟩

omit [OrderedRing R] in
theorem Marked.closed_second (m : Marked T f g h p q u) : Closed T q := by
  intro l hl
  rcases (m.faces l).mp hl with rfl|rfl|rfl
  · rw [m.second.2.2]; exact Std.le_refl _
  · exact Std.le_of_lt m.second.1
  · rw [m.second.2.1]; exact Std.le_refl _

/-- Genuine endpoints, a complete side and an SSS label, obtained
    without a hypothesis on the tiling or the location of p. -/
theorem whole_edge (a : Shape d T) (ax : Axis v) (start : Start T p v) :
    ∃ t : R, Full T p v t ∧ HasLength d p (move p v t) := by
  obtain ⟨rim,g,lg,gz,inc⟩ := start
  obtain ⟨f,lf,z,flat⟩ := rim.1
  have rise := Rim.rise (a.regular_one ax) (by simp : T ∈ [T]) rim f lf z flat
  have ne : f ≠ g := by intro eq; subst g; grind
  obtain ⟨h,w,q,u,m,len⟩ := a.choose lf lg ne
  have same := first_vertex ax z flat rise gz inc m.third.2.1 m.third.2.2
  subst u
  obtain ⟨t,pos,eq,neg⟩ := other_vertex m ax flat rise inc
  subst q
  exact ⟨t,⟨pos,m.cycle.closed_second,m.closed_second,⟨f,lf,z,flat⟩,
    ⟨h,(m.faces h).mpr (by simp),m.second.2.1,neg⟩,
    above_line a ax lf z flat rise⟩,len⟩

end Seam
