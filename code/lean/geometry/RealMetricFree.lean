import MetricFree
import RealRows

namespace Rows
open Seam

variable {e f k : Nat}

noncomputable def units (he : 0 < e) (hf : e < f) : Frame ℝ (family e f) :=
  calibrated ℝ (family e f) (Nat.mul_pos he (by omega : 0 < f))
    (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (n:=2) hf (by decide)))

/-- Conditional only on the remaining angular and boundary rules
    for this dissection. No Metric, Frame or solid argument is required. -/
theorem grid_real_without_metric (he : 0 < e) (hf : e < f) (cop : Nat.Coprime e f)
    {L : List (Tile ℝ)} (t : Dissection (family e f) L k)
    (ang : Angles (units he hf) L k)
    (caps : Caps (family e f) (diagram (units he hf) L k) k)
    (bound : k ≤ f) (T : Tile ℝ) : T ∈ L ↔ Grid k T :=
  grid_without_metric (general_short he hf cop) (Nat.mul_pos he (by omega : 0 < f))
    t ang caps bound T

#print axioms units
#print axioms grid_real_without_metric
end Rows
