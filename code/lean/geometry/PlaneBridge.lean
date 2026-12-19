import MetricFree

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}

/-- An oblique coordinate system in a Cartesian plane. -/
structure BasisLengths (d : Lengths) (u v : Point R) : Prop where
  horizontalLength : norm2 u = sq (d.b:R)
  verticalLength : norm2 v = sq (d.c:R)
  diagonalLength : norm2 (diff v u) = sq (d.a:R)

/-- Each side in Cartesian coordinates has the specified length.
    The half-planes and their vertices are in the common oblique chart. -/
def CartesianTile (d : Lengths) (u v : Point R) (T : Tile R) :=
  ∃ f g h P Q W, Marked T f g h P Q W ∧
    norm2 (diff (linear u v W) (linear u v Q)) = sq (d.a:R) ∧
    norm2 (diff (linear u v P) (linear u v W)) = sq (d.b:R) ∧
    norm2 (diff (linear u v Q) (linear u v P)) = sq (d.c:R)

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem cartesian_iff (b : BasisLengths d u v) : CartesianTile d u v T ↔ Shape d T := by
  have eq (p q : Point R) := chart_identity (p:=p) (q:=q) b.horizontalLength
    b.verticalLength b.diagonalLength
  simp only [CartesianTile,Shape,eq]

theorem metric_from_plane (b : BasisLengths d u v) (F : Frame R d)
    (tiles : ∀ T ∈ L, CartesianTile d u v T) :
    (∀ r m, Metric L (along F r m) d) ∧ (∀ r, Metric L (level F r) d) := by
  have sh : Shaped d L := fun T lt => (cartesian_iff b).mp (tiles T lt)
  exact ⟨along_metric sh F,level_metric sh F⟩

end Seam
