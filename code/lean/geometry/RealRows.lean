import PolyDescent
import Mathlib.Basic.Real.Basic
import Erdos634.ShortLengths

namespace Rows

def family (e f : Nat) : Lengths := ⟨e*f, f^2-e^2, f^2, f⟩

theorem general_short {e f : Nat} (he : 0 < e) (hf : e < f)
    (cop : Nat.Coprime e f) : Short (family e f) := by
  constructor
  · intro j x y z bound eq
    exact Erdos634.ShortLengths.short_a he hf cop (j := j) (x := x) (y := y) (z := z) bound eq
  · intro j x y z bound eq
    exact Erdos634.ShortLengths.short_b he hf cop (j := j) (x := x) (y := y) (z := z) bound eq
  · intro j x y z bound eq
    exact Erdos634.ShortLengths.short_c he hf cop (j := j) (x := x) (y := y) (z := z) bound eq

open Seam

theorem conditional_rows_real {e f k : Nat} (he : 0 < e) (hf : e < f)
    (cop : Nat.Coprime e f) {F : Frame ℝ (family e f)} {L : List (Tile ℝ)}
    {D : Diagram} (h : Inputs F L D) (cap : Caps (family e f) D k)
    (bound : k ≤ f) (r : Nat) (hr : r < k) :
    D.row r (k-r) ∧ ∀ i, 0 < i → i < k-r → D.ordinary r i :=
  rows_of_inputs (general_short he hf cop) (Nat.mul_pos he (by omega : 0 < f))
    h cap bound r hr

#print axioms general_short
#print axioms conditional_rows_real
end Rows
