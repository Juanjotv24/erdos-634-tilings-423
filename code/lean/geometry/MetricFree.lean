import WholeEdge

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}

theorem cast_pos {n : Nat} (h : 0 < n) : 0 < (n:R) := by
  have pos := cast_less (R:=R) h
  rw [Semiring.natCast_zero] at pos
  exact pos

theorem reciprocal_pos {x : R} (h : 0 < x) : 0 < x⁻¹ := by
  have eq := Field.mul_inv_cancel (a:=x) (by grind)
  apply Classical.byContradiction
  intro neg
  have := OrderedRing.mul_nonneg (Std.le_of_lt h) (show 0 ≤ -(x⁻¹) by grind)
  have := OrderedRing.zero_lt_one (R:=R)
  grind

/-- Canonical chart units, with no free scale parameters. -/
def calibrated (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (d : Lengths)
    (pa : 0 < d.a) (pb : 0 < d.b) : Frame R d :=
  ⟨(d.a:R)⁻¹,(d.b:R)⁻¹,reciprocal_pos (cast_pos pa),reciprocal_pos (cast_pos pb),
   Field.mul_inv_cancel (by have := cast_pos (R:=R) pa; grind),
   Field.mul_inv_cancel (by have := cast_pos (R:=R) pb; grind)⟩

def Shaped (d : Lengths) (L : List (Tile R)) := ∀ T ∈ L, Shape d T

theorem along_metric (sh : Shaped d L) (F : Frame R d) (r m : Nat) :
    Metric L (along F r m) d := by
  intro i T lt start
  let p := point (along F r m) i
  obtain ⟨t,full,e,len⟩ := whole_edge (sh T lt) (.inr rfl : Axis diagonal) start
  rw [(step_distance d p t).1] at len
  have eq := recover_parameter full.pos F.stepA len
  rw [eq] at full
  exact ⟨e,full⟩

theorem level_metric (sh : Shaped d L) (F : Frame R d) (r : Nat) :
    Metric L (level F r) d := by
  intro i T lt start
  let p := point (level F r) i
  obtain ⟨t,full,e,len⟩ := whole_edge (sh T lt) (.inl rfl : Axis horizontal) start
  rw [(step_distance d p t).2] at len
  have eq := recover_parameter full.pos F.stepB len
  rw [eq] at full
  exact ⟨e,full⟩

structure Dissection (d : Lengths) (L : List (Tile R)) (k : Nat) : Prop where
  shape : Shaped d L
  inside : ∀ T ∈ L, ∀ q, Closed T q → Delta (k:R) q
  cover : ∀ q, Delta (k:R) q → ∃ T ∈ L, Closed T q
  pack : Packing L

/-- Remaining gap and orientation hypotheses of the row argument. -/
structure Angles (F : Frame R d) (L : List (Tile R)) (k : Nat) : Prop where
  gap : ∀ {r n i}, (diagram F L k).row r n → 0 < i → i < n →
    (diagram F L k).ordinary r i ∨ (diagram F L k).reversed r i
  lift : ∀ {r n}, (diagram F L k).floor r n (List.replicate n Edge.b) →
    (diagram F L k).row r n

variable {F : Frame R d} {k : Nat}

theorem Dissection.tiling (t : Dissection d L k) : Tiling L (k:R) :=
  ⟨t.inside,t.cover,t.pack,fun T lt => (t.shape T lt).normal⟩

theorem Angles.rules (h : Angles F L k) (s : Shaped d L) : Rules F L k :=
  ⟨along_metric s F,level_metric s F,h.gap,h.lift⟩

theorem grid_without_metric (sh : Short d) (pa : 0 < d.a) (t : Dissection d L k)
    (ang : Angles F L k) (caps : Caps d (diagram F L k) k) (bound : k ≤ d.f)
    (T : Tile R) : T ∈ L ↔ Grid k T :=
  conditional_grid sh pa t.tiling (ang.rules t.shape) caps bound
    (fun U lu => (t.shape U lu).solid) T

end Seam
