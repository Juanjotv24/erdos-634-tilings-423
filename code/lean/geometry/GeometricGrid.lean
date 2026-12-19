import Normalize

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}

/-- Equality of the two collections of regions in both directions. -/
def GeometricGrid (L : List (Tile R)) (k : Nat) : Prop :=
  (∀ T ∈ L, ∃ U, Grid k U ∧ Same T U) ∧
  (∀ U, Grid k U → ∃ T ∈ L, Same T U)

theorem normalized_angles (F : Frame R d) (sh : Short d) (pa : 0 < d.a)
    (geo : Geometry R d) (tiles : Dissection d L k) (bound : k ≤ d.f) :
    Angles F (normalized L) k :=
  angles_proved F sh pa geo (normalized_dissection tiles) (normalized_canonical L) bound

theorem geometric_grid (sh : Short d) (pa : 0 < d.a) (geo : Geometry R d)
    (tiles : Dissection d L k) (bound : k ≤ d.f)
    (caps : Caps d (diagram F (normalized L) k) k) : GeometricGrid L k := by
  have eq := grid_from_caps sh pa geo (normalized_dissection tiles)
    (normalized_canonical L) caps bound
  constructor
  · intro U lu
    exact ⟨rewriteTile U,(eq _).mp (List.mem_map.mpr ⟨U,lu,rfl⟩),(rewrite_spec U).1⟩
  · intro U hu
    obtain ⟨T,lt,rfl⟩ := List.mem_map.mp ((eq U).mpr hu)
    exact ⟨T,lt,(rewrite_spec T).1⟩

end Seam
