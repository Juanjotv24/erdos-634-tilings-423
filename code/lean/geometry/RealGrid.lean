import Exhaustion
import RealRows

namespace Rows
open Seam

/-- This is conditional on the metric, gap, lift and cap rules. -/
theorem conditional_grid_real {e f k : Nat} (he : 0 < e) (hf : e < f)
    (cop : Nat.Coprime e f) {F : Frame ℝ (family e f)} {L : List (Tile ℝ)}
    (t : Tiling L (k:ℝ)) (h : Rules F L k)
    (caps : Caps (family e f) (diagram F L k) k) (bound : k ≤ f)
    (solid : ∀ T ∈ L, ∃ p, Inside T p) (T : Tile ℝ) :
    T ∈ L ↔ Grid k T :=
  conditional_grid (general_short he hf cop) (Nat.mul_pos he (by omega : 0 < f))
    t h caps bound solid T

#print axioms conditional_grid_real
end Rows
