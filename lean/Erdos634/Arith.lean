import Mathlib

/-!
# Arithmetic of the tile `(a, b, c) = (4, 15, 16)`

Every statement is about nonnegative integers `x, y, z` counting edges of
lengths `4, 15, 16` that partition a segment. All proofs are by `omega`.
See `lean/README.md` for the corresponding claims in `docs/claims.csv`.
-/

namespace Erdos634.Arith

/-- No segment of length 11 is a union of edges (claim K05). -/
theorem no_partition_11 : ¬ ∃ x y z : ℕ, 4 * x + 15 * y + 16 * z = 11 := by
  rintro ⟨x, y, z, h⟩
  omega

/-- The base of length 141 has three or seven edges of length 15 (claim B04, scope). -/
theorem base_141 (x y z : ℕ) (h : 4 * x + 15 * y + 16 * z = 141) : y = 3 ∨ y = 7 := by
  omega

/-- With at least four edges of length 16 on the base, exactly three have length 15
(claim B04). -/
theorem base_141_of_four_16 (x y z : ℕ) (h : 4 * x + 15 * y + 16 * z = 141) (hz : 4 ≤ z) :
    y = 3 := by
  omega

/-- Lemma 4.2 for `(e, f) = (1, 4)`: a length `4j` with `j ≤ 3` uses only `4`. -/
theorem partition_4j (j x y z : ℕ) (hj : j ≤ 3) (h : 4 * x + 15 * y + 16 * z = 4 * j) :
    x = j ∧ y = 0 ∧ z = 0 := by
  have hy : y ≤ 3 := by omega
  have hz : z ≤ 3 := by omega
  interval_cases j <;> interval_cases y <;> interval_cases z <;> omega

/-- Lemma 4.2 for `(e, f) = (1, 4)`: a length `15j` with `j ≤ 3` uses only `15`. -/
theorem partition_15j (j x y z : ℕ) (hj : j ≤ 3) (h : 4 * x + 15 * y + 16 * z = 15 * j) :
    x = 0 ∧ y = j ∧ z = 0 := by
  interval_cases j <;> omega

/-- Lemma 4.2 for `(e, f) = (1, 4)`: a length `16j` with `j ≤ 3` uses no `15`. -/
theorem partition_16j (j x y z : ℕ) (hj : j ≤ 3) (h : 4 * x + 15 * y + 16 * z = 16 * j) :
    y = 0 := by
  interval_cases j <;> omega

/-- A segment of length 60 has no edge of length 15, or exactly four and nothing else
(claims L05 and O01: the length-60 side). -/
theorem partition_60 (x y z : ℕ) (h : 4 * x + 15 * y + 16 * z = 60) :
    y = 0 ∨ (y = 4 ∧ x = 0 ∧ z = 0) := by
  omega

/-- A segment of length 75 has one or five edges of length 15 (claim O02: the bank of
length 75). -/
theorem partition_75 (x y z : ℕ) (h : 4 * x + 15 * y + 16 * z = 75) : y = 1 ∨ y = 5 := by
  omega

/-- If `64 D = 47 L` then `64 ∣ L` (claim O09: the equal side of a similar copy of
`(141, 192, 192)` with integral sides is a multiple of 64). -/
theorem side_multiple_64 (D L : ℕ) (h : 64 * D = 47 * L) : L % 64 = 0 := by
  omega

end Erdos634.Arith
