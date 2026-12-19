import AngleFree
import GridShapes

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}

/-- Geometric equality, independent of how the three constraints
    are ordered and scaled. -/
def Same (T U : Tile R) :=
  (∀ p, Closed T p ↔ Closed U p) ∧ (∀ p, Inside T p ↔ Inside U p)

variable {U V : Tile R} {x y : R}
omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Same.ident (T : Tile R) : Same T T :=
  ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩
omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Same.sym (e : Same T U) : Same U T :=
  ⟨fun p => (e.1 p).symm,fun p => (e.2 p).symm⟩
omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Same.join (a : Same T U) (b : Same U V) : Same T V :=
  ⟨fun p => (a.1 p).trans (b.1 p),fun p => (a.2 p).trans (b.2 p)⟩

theorem signs_scale {a b : R} (ha : 0 < a) :
    (0 ≤ b*a ↔ 0 ≤ b) ∧ (0 < b*a ↔ 0 < b) := by
  refine ⟨⟨fun h => ?_,fun h => OrderedRing.mul_nonneg h (Std.le_of_lt ha)⟩,
    ⟨positive_factor ha,fun h => OrderedRing.mul_pos h ha⟩⟩
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos (show 0 < -b by grind) ha
  grind

/- Barycentric evaluation needs no division. -/
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem bary (f : Face R) (p q u w : Point R) (a b c : R)
    (sum : a+b+c = 1) (hx : w.1 = a*p.1+b*q.1+c*u.1)
    (hy : w.2 = a*p.2+b*q.2+c*u.2) :
    val f w = a*val f p+b*val f q+c*val f u := by
  unfold val
  rw [hx,hy]
  have z : f.z = (a+b+c)*f.z := by rw [sum];grind
  grind

theorem region_test (m : Marked T f g h p q u) (w : Point R) (a b c : R)
    (sum : a+b+c = 1) (hx : w.1 = a*p.1+b*q.1+c*u.1)
    (hy : w.2 = a*p.2+b*q.2+c*u.2) :
    (Closed T w ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∧
    (Inside T w ↔ 0 < a ∧ 0 < b ∧ 0 < c) := by
  have ef := bary f p q u w a b c sum hx hy
  have eg := bary g p q u w a b c sum hx hy
  have eh := bary h p q u w a b c sum hx hy
  rw [m.second.2.2,m.third.2.1] at ef
  rw [m.first.2.1,m.third.2.2] at eg
  rw [m.first.2.2,m.second.2.1] at eh
  have F : val f w = a*val f p := by grind
  have G : val g w = b*val g q := by grind
  have H : val h w = c*val h u := by grind
  have sf := signs_scale (b:=a) m.first.1
  have sg := signs_scale (b:=b) m.second.1
  have sh := signs_scale (b:=c) m.third.1
  have mem := m.faces
  simp only [Closed,Inside,mem]
  grind

theorem lower_region (m : Marked T f g h (x,y+1) (x+1,y) (x,y)) :
    Same T (direct x y) := by
  have aux (w : Point R) := region_test m w (w.2-y) (w.1-x) (x+y+1-w.1-w.2)
    (by grind) (by simp only;grind) (by simp only;grind)
  constructor <;> intro w
  · rw [(aux w).1]; simp only [Closed,direct,List.forall_mem_cons,val];grind
  · rw [(aux w).2]; simp only [Inside,direct,List.forall_mem_cons,val];grind

theorem upper_region (m : Marked T f g h (x+1,y+1) (x,y+1) (x+1,y)) :
    Same T (inverse x y) := by
  have aux (w : Point R) := region_test m w (w.1+w.2-x-y-1) (x+1-w.1) (y+1-w.2)
    (by grind) (by simp only;grind) (by simp only;grind)
  constructor <;> intro w
  · rw [(aux w).1]; simp only [Closed,inverse,List.forall_mem_cons,val];grind
  · rw [(aux w).2]; simp only [Inside,inverse,List.forall_mem_cons,val];grind

end Seam
