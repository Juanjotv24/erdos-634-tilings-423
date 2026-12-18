import Mathlib

/-!
# Lemma 4.2 (Short lengths)

`report/sections/04-rigidity.tex`, Lemma `lem:short` (claim R02).

Let `0 < e < f` be coprime, `a = e f`, `b = f² - e²`, `c = f²` and `j < f`.
A partition `x a + y b + z c` of `j a` is `j a` itself; a partition of `j b` is
`j b` itself; a partition of `j c` uses no `b`. The proofs follow the text:
reduce modulo `f`, use `gcd(e, f) = 1`, then compare sizes.

The core is proved over `ℤ` (`part_a`, `part_b`, `part_c`); the statements over `ℕ`
are `short_a`, `short_b`, `short_c`. They hold for every `j < f`, in particular for
`1 ≤ j < f` as in the report.
-/

namespace Erdos634.ShortLengths

/-- If `0 ≤ f q < f` then `q = 0`. -/
private lemma eq_zero_of_mul_lt {f q : ℤ} (hf : 0 < f) (h0 : 0 ≤ f * q) (h1 : f * q < f) :
    q = 0 := by
  have hq0 : 0 ≤ q := by
    by_contra h
    push Not at h
    nlinarith
  have hq1 : q < 1 := by
    by_contra h
    push Not at h
    nlinarith
  omega

/-- `f ∣ e^n m` with `e, f` coprime gives `f ∣ m`. -/
private lemma dvd_of_dvd_pow_mul {e f m : ℤ} (hc : IsCoprime e f) (n : ℕ)
    (h : f ∣ e ^ n * m) : f ∣ m :=
  (hc.pow_left (m := n)).symm.dvd_of_dvd_mul_left h

section Int

variable {e f j x y z : ℤ}

/-- Partitions of `j a`. -/
theorem part_a (he : 0 < e) (hef : e < f) (hc : IsCoprime e f) (hj : j < f)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x * (e * f) + y * (f ^ 2 - e ^ 2) + z * f ^ 2 = j * (e * f)) :
    x = j ∧ y = 0 ∧ z = 0 := by
  have hf : 0 < f := by linarith
  -- Modulo `f`: `y b ≡ -y e² ≡ 0`, hence `y = f ℓ`.
  have hfy : f ∣ y :=
    dvd_of_dvd_pow_mul hc 2 ⟨x * e + y * f + z * f - j * e, by linear_combination -h⟩
  obtain ⟨l, rfl⟩ := hfy
  have hl : 0 ≤ l := by
    by_contra hl
    push Not at hl
    nlinarith
  -- Divide by `f`.
  have h2 : e * x + l * (f ^ 2 - e ^ 2) + z * f = j * e := by
    have : f * (e * x + l * (f ^ 2 - e ^ 2) + z * f) = f * (j * e) := by
      linear_combination h
    exact mul_left_cancel₀ hf.ne' this
  -- `e (j - x + ℓ e) = f (ℓ f + z)`, so `j - x + ℓ e = m f` and `z = m e - ℓ f`.
  obtain ⟨m, hm⟩ : f ∣ j - x + l * e :=
    dvd_of_dvd_pow_mul hc 1 ⟨l * f + z, by linear_combination -h2⟩
  have hz' : z = e * m - l * f := by
    have : f * z = f * (e * m - l * f) := by linear_combination h2 + e * hm
    exact mul_left_cancel₀ hf.ne' this
  rcases hl.lt_or_eq with hl | hl
  · -- `ℓ > 0` forces `m > ℓ`, hence `j - x ≥ f`: impossible.
    exfalso
    have hml : l + 1 ≤ m := by
      by_contra hml
      have hml' : m ≤ l := by omega
      nlinarith [mul_nonneg (sub_nonneg.2 hml') he.le, mul_pos (sub_pos.2 hef) hl]
    nlinarith [mul_nonneg (sub_nonneg.2 hml) hf.le, mul_nonneg hl.le (sub_nonneg.2 hef.le)]
  · -- `ℓ = 0`: `j - x` is a multiple of `f` in `[0, f)`.
    subst hl
    have hxj : x ≤ j := by nlinarith [mul_nonneg hz hf.le]
    have hm0 : m = 0 := eq_zero_of_mul_lt hf (by linarith) (by linarith)
    subst hm0
    refine ⟨by linarith, by ring, by linarith⟩

/-- Partitions of `j b`. -/
theorem part_b (he : 0 < e) (hef : e < f) (hc : IsCoprime e f) (hj0 : 0 ≤ j) (hj : j < f)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x * (e * f) + y * (f ^ 2 - e ^ 2) + z * f ^ 2 = j * (f ^ 2 - e ^ 2)) :
    x = 0 ∧ y = j ∧ z = 0 := by
  have hf : 0 < f := by linarith
  have hb : 0 < f ^ 2 - e ^ 2 := by nlinarith [mul_pos (sub_pos.2 hef) (add_pos he hf)]
  have hyj : y ≤ j := by
    nlinarith [mul_nonneg hx (mul_pos he hf).le, mul_nonneg hz (sq_nonneg f)]
  -- Modulo `f`: `y ≡ j`.
  obtain ⟨q, hq⟩ : f ∣ j - y :=
    dvd_of_dvd_pow_mul hc 2 ⟨j * f - y * f - x * e - z * f, by linear_combination h⟩
  have hq0 : q = 0 := eq_zero_of_mul_lt hf (by linarith) (by linarith)
  subst hq0
  have hyj' : y = j := by linarith
  subst hyj'
  have hsum : x * (e * f) + z * f ^ 2 = 0 := by linarith
  have hx0 : x = 0 := by
    nlinarith [mul_nonneg hx (mul_pos he hf).le, mul_nonneg hz (sq_nonneg f), mul_pos he hf]
  subst hx0
  refine ⟨rfl, rfl, ?_⟩
  nlinarith [mul_pos hf hf]

/-- Partitions of `j c` use no `b`. -/
theorem part_c (he : 0 < e) (hef : e < f) (hc : IsCoprime e f) (hj : j < f)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x * (e * f) + y * (f ^ 2 - e ^ 2) + z * f ^ 2 = j * f ^ 2) :
    y = 0 := by
  have hf : 0 < f := by linarith
  by_contra hy0
  have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  -- Modulo `f`: `y = f ℓ` with `ℓ ≥ 1`.
  obtain ⟨l, rfl⟩ : f ∣ y :=
    dvd_of_dvd_pow_mul hc 2 ⟨x * e + y * f + z * f - j * f, by linear_combination -h⟩
  have hl : 0 < l := by
    by_contra hl
    push Not at hl
    nlinarith
  have h3 : x * e + l * (f ^ 2 - e ^ 2) + z * f = j * f := by
    have : f * (x * e + l * (f ^ 2 - e ^ 2) + z * f) = f * (j * f) := by
      linear_combination h
    exact mul_left_cancel₀ hf.ne' this
  -- `f (j - z - ℓ f) = e (x - ℓ e)`, so `x = ℓ e + f s` and `j - z = ℓ f + e s`.
  obtain ⟨s, hs⟩ : f ∣ x - l * e :=
    dvd_of_dvd_pow_mul hc 1 ⟨j - z - l * f, by linear_combination h3⟩
  have hjz : j - z - l * f = e * s := by
    have : f * (j - z - l * f) = f * (e * s) := by linear_combination -h3 + e * hs
    exact mul_left_cancel₀ hf.ne' this
  -- In both cases `j - z ≥ f`, contradicting `j < f`.
  rcases le_or_gt 0 s with hs0 | hs0
  · nlinarith [mul_nonneg he.le hs0, mul_nonneg (sub_nonneg.2 (show (1 : ℤ) ≤ l by omega)) hf.le]
  · have hlt : 1 - s ≤ l := by
      by_contra hlt
      have hlt' : l ≤ -s := by omega
      nlinarith [mul_nonneg (sub_nonneg.2 hlt') he.le, mul_pos (neg_pos.2 hs0) (sub_pos.2 hef)]
    nlinarith [mul_nonneg (sub_nonneg.2 hlt) hf.le,
      mul_nonneg (neg_nonneg.2 hs0.le) (sub_nonneg.2 hef.le)]

end Int

/-! ## Statements over `ℕ` -/

section Nat

variable {e f j x y z : ℕ}

private lemma cast_eq (hef : e < f) (n : ℕ)
    (h : x * (e * f) + y * (f ^ 2 - e ^ 2) + z * f ^ 2 = n) :
    (x : ℤ) * (e * f) + y * (f ^ 2 - e ^ 2) + z * f ^ 2 = n := by
  have hle : e ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left hef.le 2
  have := congrArg (fun k : ℕ => (k : ℤ)) h
  push_cast [Nat.cast_sub hle] at this
  exact this

/-- Lemma 4.2, first claim: every partition of `j a` uses only `a`. -/
theorem short_a (he : 0 < e) (hef : e < f) (hc : Nat.Coprime e f) (hj : j < f)
    (h : x * (e * f) + y * (f ^ 2 - e ^ 2) + z * f ^ 2 = j * (e * f)) :
    x = j ∧ y = 0 ∧ z = 0 := by
  have hZ := cast_eq hef _ h
  push_cast at hZ
  obtain ⟨h1, h2, h3⟩ := part_a (by exact_mod_cast he) (by exact_mod_cast hef)
    (Nat.isCoprime_iff_coprime.2 hc) (by exact_mod_cast hj)
    (Nat.cast_nonneg x) (Nat.cast_nonneg y) (Nat.cast_nonneg z) hZ
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- Lemma 4.2, second claim: every partition of `j b` uses only `b`. -/
theorem short_b (he : 0 < e) (hef : e < f) (hc : Nat.Coprime e f) (hj : j < f)
    (h : x * (e * f) + y * (f ^ 2 - e ^ 2) + z * f ^ 2 = j * (f ^ 2 - e ^ 2)) :
    x = 0 ∧ y = j ∧ z = 0 := by
  have hle : e ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left hef.le 2
  have hZ := cast_eq hef _ h
  push_cast [Nat.cast_sub hle] at hZ
  obtain ⟨h1, h2, h3⟩ := part_b (by exact_mod_cast he) (by exact_mod_cast hef)
    (Nat.isCoprime_iff_coprime.2 hc) (Nat.cast_nonneg j) (by exact_mod_cast hj)
    (Nat.cast_nonneg x) (Nat.cast_nonneg y) (Nat.cast_nonneg z) hZ
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- Lemma 4.2, third claim: no partition of `j c` uses `b`. -/
theorem short_c (he : 0 < e) (hef : e < f) (hc : Nat.Coprime e f) (hj : j < f)
    (h : x * (e * f) + y * (f ^ 2 - e ^ 2) + z * f ^ 2 = j * f ^ 2) :
    y = 0 := by
  have hZ := cast_eq hef _ h
  push_cast at hZ
  exact_mod_cast part_c (by exact_mod_cast he) (by exact_mod_cast hef)
    (Nat.isCoprime_iff_coprime.2 hc) (by exact_mod_cast hj)
    (Nat.cast_nonneg x) (Nat.cast_nonneg y) (Nat.cast_nonneg z) hZ

/-- Lemma 4.2 exactly as stated in the report, for `1 ≤ j < f`. -/
theorem short_lengths (he : 0 < e) (hef : e < f) (hc : Nat.Coprime e f)
    (_hj1 : 1 ≤ j) (hj : j < f) :
    (x * (e * f) + y * (f ^ 2 - e ^ 2) + z * f ^ 2 = j * (e * f) → x = j ∧ y = 0 ∧ z = 0) ∧
    (x * (e * f) + y * (f ^ 2 - e ^ 2) + z * f ^ 2 = j * (f ^ 2 - e ^ 2) →
      x = 0 ∧ y = j ∧ z = 0) ∧
    (x * (e * f) + y * (f ^ 2 - e ^ 2) + z * f ^ 2 = j * f ^ 2 → y = 0) :=
  ⟨short_a he hef hc hj, short_b he hef hc hj, short_c he hef hc hj⟩

end Nat

end Erdos634.ShortLengths
