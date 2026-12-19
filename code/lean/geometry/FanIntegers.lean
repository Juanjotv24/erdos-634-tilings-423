import FanChoice

namespace Rows

structure Modulus (d : Lengths) : Prop where
  large : 1 < d.f
  da : d.f ∣ d.a
  dc : d.f ∣ d.c
  cancel : ∀ x, d.f ∣ d.b*x → d.f ∣ x
  bp : 0 < d.b
  ac : d.a < d.c

theorem family_modulus {d : Lengths} {e f : Nat} (he : 0 < e) (hf : e < f)
    (cop : Nat.Coprime e f)
    (da : d.a = e*f) (db : d.b = f^2-e^2) (dc : d.c = f^2) (df : d.f = f) :
    Modulus d := by
  have pow := Nat.pow_lt_pow_left (n:=2) hf (by decide)
  have div : f ∣ f^2 := by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _
  constructor
  · omega
  · rw [df,da];exact Nat.dvd_mul_left _ _
  · rw [df,dc];exact div
  · intro x h
    rw [df,db] at h
    rw [df]
    apply (cop.symm.pow_right 2).dvd_of_dvd_mul_left
    have H := Nat.dvd_sub (Nat.dvd_mul_right_of_dvd div x) h
    rw [← Nat.sub_mul,show f^2-(f^2-e^2) = e^2 by omega] at H
    exact H
  · omega
  · rw [da,dc,Nat.pow_two]; exact Nat.mul_lt_mul_of_pos_right hf (by omega)

def nextY (d : Lengths) (x y : Nat) := d.b^2*x+d.c^2*y
def nextX (d : Lengths) (x y : Nat) := d.a^2*x-nextY d x y

theorem next_bound {d : Lengths} (m : Modulus d) {x y : Nat}
    (nd : ¬ d.f ∣ x) (le : nextY d x y ≤ d.a^2*x) :
    0 < nextX d x y ∧ ¬ d.f ∣ nextX d x y := by
  have div (n : Nat) (h : d.f ∣ n) (u : Nat) : d.f ∣ n^2*u := by
    rw [Nat.pow_two]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd h n) u
  have no : ¬ d.f ∣ nextX d x y := by
    intro bad
    have extra := Nat.dvd_sub (div _ m.da x) bad
    rw [show d.a^2*x-nextX d x y = nextY d x y by unfold nextX;omega] at extra
    have H := (Nat.dvd_add_iff_left (div _ m.dc y)).mpr extra
    rw [Nat.pow_two,Nat.mul_assoc] at H
    exact nd (m.cancel x (m.cancel _ H))
  refine ⟨?_,no⟩
  by_cases z : nextX d x y = 0
  · rw [z] at no;exact False.elim (no (Nat.dvd_zero _))
  omega

theorem increase {d : Lengths} (m : Modulus d) {x y i : Nat}
    (h : i*x ≤ d.a^2*y) : (i+1)*nextX d x y ≤ d.a^2*nextY d x y := by
  have ac := Nat.mul_le_mul_right y (Nat.le_of_lt (Nat.pow_lt_pow_left (n:=2) m.ac (by decide)))
  have le : (i+1)*x ≤ nextY d x y := by
    have left := Nat.mul_le_mul_right x (show 1 ≤ d.b^2 from
      Nat.pow_lt_pow_left (n:=2) m.bp (by decide))
    unfold nextY
    rw [Nat.succ_mul]
    omega
  calc
    _ ≤ (i+1)*(d.a^2*x) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = d.a^2*((i+1)*x) := Nat.mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ le

theorem finite_fan {d : Lengths} (m : Modulus d) {x y : Nat} (px : 0 < x)
    (h : (d.a^2+1)*x ≤ d.a^2*y) (le : nextY d x y ≤ d.a^2*x) : False := by
  have ac := Nat.mul_le_mul_right y (Nat.le_of_lt (Nat.pow_lt_pow_left (n:=2) m.ac (by decide)))
  unfold nextY at le
  rw [Nat.succ_mul] at h
  omega

end Rows
