import FamilyShape

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}

variable {t : R}

theorem diagonal_height (a : AtSide d T p diagonal t w f g h) :
    0 < (w.1-p.1)+(w.2-p.2) := by
  have pos := a.marked.first.1
  have z := a.marked.third.2.1
  have flat := a.flat
  have rise := a.rise
  apply positive_factor (a := (w.1-p.1)+(w.2-p.2)) rise
  simp only [slope,up,diagonal,val] at pos z flat ⊢
  have eq : f.x = f.y := by grind
  rw [eq] at pos z
  grind

/-- If the third vertex were beyond the vertical ray, the
    vertical ray itself would be strictly inside the wedge. -/
theorem vertical_inside (a : AtSide d T p diagonal t w f g h)
    (bad : p.1 < w.1) : Soon fun s => Inside T (move p up s) := by
  have pos := diagonal_height a
  have rise : 0 < slope g up := by
    apply positive_factor pos
    have inc := OrderedRing.mul_pos (show 0 < w.1-p.1 by grind) a.inc
    have z := a.marked.third.2.2
    have y := a.marked.first.2.1
    simp only [val,slope,diagonal,up] at inc z y ⊢
    grind
  apply eventually_all T (fun l s => 0 < val l (move p up s))
  intro l hl
  simp only [travel]
  rcases (a.marked.faces l).mp hl with rfl|rfl|rfl
  · rw [a.marked.third.2.1]
    exact ⟨1, OrderedRing.zero_lt_one, fun _ hs _ => by
      have := OrderedRing.mul_pos a.rise hs;grind⟩
  · rw [a.marked.third.2.2]
    exact ⟨1, OrderedRing.zero_lt_one, fun _ hs _ => by
      have := OrderedRing.mul_pos rise hs;grind⟩
  · exact affine_pos _ a.marked.third.1

theorem wedge_bound (pack : Packing L) (lt : T ∈ L) (right : direct p.1 p.2 ∈ L)
    (a : AtSide d T p diagonal t w f g h) : w.1 ≤ p.1 := by
  by_cases bad : p.1 < w.1
  · have small : Soon fun s : R => s < 1 := ⟨1, OrderedRing.zero_lt_one, fun _ _ hi => hi⟩
    obtain ⟨s,hs,inside,lo⟩ := ((vertical_inside a bad).both small).sample
    have room : Soon fun u : R => u < 1-s := ⟨1-s,by grind,fun _ _ hi => hi⟩
    obtain ⟨u,hu,ok,hi⟩ := ((inside.tiny horizontal).both room).sample
    have eq := pack T lt _ right _ ok (by
      simp only [Inside,direct,List.forall_mem_cons,val,move,horizontal,up];grind)
    have closed := a.full.right
    have := a.full.pos
    rw [eq] at closed
    simp only [Closed,direct,List.forall_mem_cons,val,move,diagonal] at closed
    grind
  grind

/-- The gap corner has positive Euclidean dot product. -/
theorem acute_gap (geo : Geometry R d) (a : AtSide d T p diagonal t w f g h)
    (le : w.1 ≤ p.1) :
    distance2 d (move p diagonal t) w < distance2 d p (move p diagonal t) + distance2 d p w := by
  have gt : 0 < C R d-B R d+A R d := by have := geo.obtuse;have := geo.pa;grind
  have h1 := OrderedRing.mul_pos gt (diagonal_height a)
  have h2 := OrderedRing.mul_nonneg (Std.le_of_lt geo.pa) (show 0 ≤ p.1-w.1 by grind)
  have h3 := OrderedRing.mul_pos a.full.pos (show 0 <
    (C R d-B R d+A R d)*((w.1-p.1)+(w.2-p.2)) + 2*A R d*(p.1-w.1) by grind)
  simp only [A,B,C,sq,distance2,move,diagonal] at h3 ⊢
  grind

end Seam
