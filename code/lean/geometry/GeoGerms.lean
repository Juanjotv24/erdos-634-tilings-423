/- One-sided limits of affine functions. Only Lean core is required.
   All statements are uniform over linearly ordered fields. -/
namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def Soon (P : R → Prop) : Prop :=
  ∃ e : R, 0 < e ∧ ∀ t : R, 0 < t → t < e → P t

def Often (P : R → Prop) : Prop :=
  ∀ e : R, 0 < e → ∃ t : R, 0 < t ∧ t < e ∧ P t

variable {P Q : R → Prop}

theorem smaller {x : R} (h : 0 < x) : ∃ t : R, 0 < t ∧ t < x := by
  have two : (0:R) < 1+1 := by have := OrderedRing.zero_lt_one (R:=R); grind
  have eq := Field.mul_inv_cancel (a:=(1:R)+1) (by grind)
  have he : x * (1+1)⁻¹ + x * (1+1)⁻¹ = x := by
    calc
      _ = x * ((1+1)*(1+1)⁻¹) := by grind
      _ = x := by rw [eq]; grind
  exact ⟨x * (1+1)⁻¹, by grind, by grind⟩

omit [OrderedRing R] in
theorem Soon.both (a : Soon P) (b : Soon Q) : Soon fun t => P t ∧ Q t := by
  obtain ⟨x,hx,f⟩ := a
  obtain ⟨y,hy,g⟩ := b
  rcases (show x ≤ y ∨ y ≤ x from Std.le_total) with h|h
  · exact ⟨x,hx,fun t p q => ⟨f t p q,g t p (Std.lt_of_lt_of_le q h)⟩⟩
  · exact ⟨y,hy,fun t p q => ⟨f t p (Std.lt_of_lt_of_le q h),g t p q⟩⟩

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Soon.mono (a : Soon P) (imp : ∀ t, P t → Q t) : Soon Q := by
  obtain ⟨x,hx,f⟩ := a
  exact ⟨x,hx,fun t p q => imp t (f t p q)⟩

theorem Soon.sample (a : Soon P) : ∃ t, 0 < t ∧ P t := by
  obtain ⟨x,hx,f⟩ := a
  obtain ⟨t,ht,lt⟩ := smaller hx
  exact ⟨t,ht,f t ht lt⟩

theorem Soon.often (a : Soon P) : Often P := by
  intro e he
  have b : Soon (fun t => t < e) := ⟨e,he,fun _ _ lt => lt⟩
  exact (b.both a).sample

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Often.meet (a : Often P) (b : Soon Q) : ∃ t, P t ∧ Q t := by
  obtain ⟨e,he,g⟩ := b
  obtain ⟨t,ht,tiny,p⟩ := a e he
  exact ⟨t,p,g t ht tiny⟩

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Often.mono (a : Often P) (imp : ∀ t, P t → Q t) : Often Q := by
  intro e he
  obtain ⟨t,ht,lt,p⟩ := a e he
  exact ⟨t,ht,lt,imp t p⟩

theorem eventually_all {X : Type} (L : List X) (F : X → R → Prop)
    (h : ∀ x ∈ L, Soon (F x)) : Soon (fun t => ∀ x ∈ L, F x t) := by
  induction L with
  | nil => exact ⟨1, OrderedRing.zero_lt_one, by simp⟩
  | cons x xs ih =>
    have step := (h x (by simp)).both (ih (fun u hu => h u (by simp [hu])))
    exact step.mono (by simp)

theorem one_recurs {X : Type} (L : List X) (F : X → R → Prop)
    (h : Often (fun t => ∃ x ∈ L, F x t)) : ∃ x ∈ L, Often (F x) := by
  apply Classical.byContradiction
  intro bad
  have none : ∀ x ∈ L, Soon (fun t => ¬ F x t) := by
    intro x hx
    apply Classical.byContradiction
    intro notSoon
    apply bad
    refine ⟨x,hx,?_⟩
    intro e he
    apply Classical.byContradiction
    intro no
    exact notSoon ⟨e,he,fun t p q r => no ⟨t,p,q,r⟩⟩
  obtain ⟨t,⟨x,hx,yes⟩,no⟩ := h.meet (eventually_all L _ none)
  exact no x hx yes

theorem affine_pos {a : R} (b : R) (h : 0 < a) :
    Soon (fun t => 0 < a + b*t) := by
  by_cases neg : b < 0
  · have hb : 0 < -b := by grind
    have eq := Field.mul_inv_cancel (a:=-b) (by grind)
    have inv : 0 < (-b)⁻¹ := by
      apply Classical.byContradiction
      intro hi
      have := OrderedRing.mul_nonneg (Std.le_of_lt hb) (show 0 ≤ -((-b)⁻¹) by grind)
      have := OrderedRing.zero_lt_one (R:=R)
      grind
    refine ⟨(-b)⁻¹*a,OrderedRing.mul_pos inv h,?_⟩
    intro t ht tiny
    have lt := OrderedRing.mul_lt_mul_of_pos_left tiny hb
    have E : -b * ((-b)⁻¹ * a) = a := by
      rw [← Semiring.mul_assoc,eq]; grind
    grind
  · refine ⟨1,OrderedRing.zero_lt_one,?_⟩
    intro t ht _
    have := OrderedRing.mul_nonneg (Std.not_lt.mp neg) (Std.le_of_lt ht)
    grind

theorem limit {a b : R} (h : Often (fun t => 0 ≤ a + b*t)) : 0 ≤ a := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨_,_,_⟩ := h.meet (affine_pos (-b) (show 0 < -a by grind))
  grind

end Seam
