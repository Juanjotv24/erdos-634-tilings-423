import Rigidity
import RealAngles
import PlaneBridge

namespace Rows
open Seam

variable {e f k : Nat} {L : List (Tile ℝ)}

/-- Both previous boundary obligations follow from a dissection. -/
theorem boundary_real (he : 0 < e) (hf : e < f) (cop : Nat.Coprime e f)
    (tiles : Dissection (family e f) L k) (bound : k ≤ f) :
    Caps (family e f) (diagram (units he hf) L k) k := by
  have modu := family_modulus (d:=family e f) he hf cop rfl rfl rfl rfl
  have pa : 0 < (family e f).a := Nat.mul_pos he (by omega : 0 < f)
  exact caps_proved _ (calibrated ℝ (turn (family e f)) pa (Nat.lt_trans pa modu.ac))
    modu (family_geometry he hf cop) (general_short he hf cop) tiles bound

/-- All tiles are grid regions and all grid regions occur.
    No extra row, metric, boundary, angle or normalization hypothesis. -/
theorem rigidity_real (he : 0 < e) (hf : e < f) (cop : Nat.Coprime e f)
    (tiles : Dissection (family e f) L k) (bound : k ≤ f) : GeometricGrid L k :=
  grid_real_from_caps he hf cop tiles bound
    (boundary_real he hf cop (normalized_dissection tiles) bound)

/-- Same theorem using Cartesian side measurements in the given chart. -/
theorem rigidity_cartesian (he : 0 < e) (hf : e < f) (cop : Nat.Coprime e f)
    {u v : Point ℝ} (basis : BasisLengths (family e f) u v)
    (sides : ∀ T ∈ L, CartesianTile (family e f) u v T)
    (contained : ∀ T ∈ L, ∀ q, Closed T q → Delta (k:ℝ) q)
    (covers : ∀ q, Delta (k:ℝ) q → ∃ T ∈ L, Closed T q)
    (packed : Packing L) (bound : k ≤ f) : GeometricGrid L k :=
  rigidity_real he hf cop ⟨fun T lt => (cartesian_iff basis).mp (sides T lt),
    contained,covers,packed⟩ bound

#print axioms boundary_real
#print axioms rigidity_real
#print axioms rigidity_cartesian

end Rows
