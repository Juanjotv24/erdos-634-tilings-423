import Oblique

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}

/-- Ordered half-plane description. Each named face is opposite
    the corresponding vertex. The order of the list T is irrelevant. -/
structure Marked (T : Tile R) (f g h : Face R) (p q u : Point R) : Prop where
  faces : ∀ l, l ∈ T ↔ l = f ∨ l = g ∨ l = h
  first : 0 < val f p ∧ val g p = 0 ∧ val h p = 0
  second : 0 < val g q ∧ val h q = 0 ∧ val f q = 0
  third : 0 < val h u ∧ val f u = 0 ∧ val g u = 0

/-- SSS in an arbitrary orientation, including reflected triangles. -/
def Shape (d : Lengths) (T : Tile R) : Prop :=
  ∃ f g h p q u, Marked T f g h p q u ∧
    distance2 d q u = sq (d.a:R) ∧ distance2 d u p = sq (d.b:R) ∧
    distance2 d p q = sq (d.c:R)

def HasLength (d : Lengths) (p q : Point R) :=
  ∃ e : Edge, distance2 d p q = sq (length d e : R)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem HasLength.swap (a : HasLength d p q) : HasLength d q p := by
  obtain ⟨e,he⟩ := a
  exact ⟨e,(distance_symm _ _ _).trans he⟩

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Marked.cycle (a : Marked T f g h p q u) : Marked T g h f q u p := by
  refine ⟨fun l => ?_,a.second,a.third,a.first⟩
  rw [a.faces]; grind

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Marked.flip (a : Marked T f g h p q u) : Marked T f h g p u q := by
  refine ⟨fun l => ?_,?_,?_,?_⟩
  · rw [a.faces]; grind
  · exact ⟨a.first.1,a.first.2.2,a.first.2.1⟩
  · exact ⟨a.third.1,a.third.2.2,a.third.2.1⟩
  · exact ⟨a.second.1,a.second.2.2,a.second.2.1⟩

/- Relabel the chosen supporting and entering faces, without
    prescribing which of a, b or c is being traversed. -/
omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Shape.choose (a : Shape d T) (lt : f ∈ T) (lu : g ∈ T) (ne : f ≠ g) :
    ∃ h p q u, Marked T f g h p q u ∧ HasLength d u q := by
  obtain ⟨x,y,z,P,Q,U,m,ha,hb,hc⟩ := a
  have ab : HasLength d Q U := ⟨.a,ha⟩
  have bc : HasLength d U P := ⟨.b,hb⟩
  have ca : HasLength d P Q := ⟨.c,hc⟩
  rw [m.faces] at lt lu
  rcases lt with rfl|rfl|rfl <;> rcases lu with rfl|rfl|rfl
  · contradiction
  · exact ⟨_,_,_,_,m,ab.swap⟩
  · exact ⟨_,_,_,_,m.flip,ab⟩
  · exact ⟨_,_,_,_,m.cycle.flip,bc⟩
  · contradiction
  · exact ⟨_,_,_,_,m.cycle,bc.swap⟩
  · exact ⟨_,_,_,_,m.cycle.cycle,ca.swap⟩
  · exact ⟨_,_,_,_,m.cycle.cycle.flip,ca⟩
  · contradiction

theorem Shape.normal (a : Shape d T) (l : Face R) (lt : l ∈ T) :
    l.x ≠ 0 ∨ l.y ≠ 0 := by
  obtain ⟨x,y,z,P,Q,U,m,_⟩ := a
  have sep (w : Face R) (p q : Point R) (pos : 0 < val w p) (eq : val w q = 0) :
      w.x ≠ 0 ∨ w.y ≠ 0 := by
    by_cases zero : w.x = 0 ∧ w.y = 0
    · simp only [val,zero.1,zero.2] at pos eq; grind
    grind
  rcases (m.faces l).mp lt with rfl|rfl|rfl
  · exact sep _ _ _ m.first.1 m.second.2.2
  · exact sep _ _ _ m.second.1 m.third.2.2
  · exact sep _ _ _ m.third.1 m.first.2.2

end Seam
