import GeometricGrid
import RealMetricFree

namespace Rows
open Seam

variable {e f k : Nat} {L : List (Tile ℝ)}

theorem family_geometry (he : 0 < e) (hf : e < f) (cop : Nat.Coprime e f) :
    Geometry ℝ (family e f) :=
  geometry_of_family he hf (general_short he hf cop) rfl rfl rfl rfl

/-- Both old row obligations. There is no assumption on boundary words. -/
theorem row_angles_real (he : 0 < e) (hf : e < f) (cop : Nat.Coprime e f)
    (tiles : Dissection (family e f) L k) (bound : k ≤ f) :
    Angles (units he hf) (normalized L) k :=
  normalized_angles (units he hf) (general_short he hf cop)
    (Nat.mul_pos he (by omega : 0 < f)) (family_geometry he hf cop) tiles bound

/-- No bound on k. The supported row and the output are stated in the
    normalized presentation. The gap index alone must be less than f. -/
theorem short_gap_real (he : 0 < e) (hf : e < f) (cop : Nat.Coprime e f)
    (tiles : Dissection (family e f) L k) {m r n : Nat}
    (hm : 0 < m) (small : m < f)
    (row : (diagram (units he hf) (normalized L) k).row r n) (lt : m < n) :
    (diagram (units he hf) (normalized L) k).ordinary r m :=
  short_gap (general_short he hf cop) (Nat.mul_pos he (by omega : 0 < f))
    (family_geometry he hf cop) (normalized_dissection tiles) (normalized_canonical L)
    m hm small row lt

/-- The outstanding strip boundary hypotheses are collected in Caps. -/
theorem grid_real_from_caps (he : 0 < e) (hf : e < f) (cop : Nat.Coprime e f)
    (tiles : Dissection (family e f) L k) (bound : k ≤ f)
    (caps : Caps (family e f) (diagram (units he hf) (normalized L) k) k) :
    GeometricGrid L k :=
  geometric_grid (general_short he hf cop) (Nat.mul_pos he (by omega : 0 < f))
    (family_geometry he hf cop) tiles bound caps

#print axioms family_geometry
#print axioms row_angles_real
#print axioms short_gap_real
#print axioms grid_real_from_caps

end Rows
