/- Length certificates for the two banks of a seam. No geometric axioms. -/
namespace Rows

structure Lengths where
  a : Nat
  b : Nat
  c : Nat
  f : Nat

def total (d : Lengths) (x y z : Nat) := x*d.a + y*d.b + z*d.c

structure Short (d : Lengths) : Prop where
  a : ∀ {j x y z}, j < d.f → total d x y z = j*d.a → x=j ∧ y=0 ∧ z=0
  b : ∀ {j x y z}, j < d.f → total d x y z = j*d.b → x=0 ∧ y=j ∧ z=0
  c : ∀ {j x y z}, j < d.f → total d x y z = j*d.c → y=0

def fixed : Lengths := ⟨4,15,16,4⟩

theorem fixed_short : Short fixed := by
  constructor <;> intro j x y z bound eq <;> simp [total, fixed] at *
  · have : y = 0 := by omega
    have : z = 0 := by omega
    omega
  · have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
    rcases this with H|H|H|H <;> omega
  · have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
    rcases this with H|H|H|H <;> omega

inductive Edge where
  | a | b | c
  deriving DecidableEq

def length (d : Lengths) : Edge → Nat
  | .a => d.a
  | .b => d.b
  | .c => d.c

def span (d : Lengths) (w : List Edge) := (w.map (length d)).sum

theorem span_count (d : Lengths) (w : List Edge) :
    span d w = total d (w.count .a) (w.count .b) (w.count .c) := by
  induction w with
  | nil => simp [span,total]
  | cons e t ih =>
    unfold span total at *
    cases e <;> simp [length, Nat.add_mul, ih] <;> omega

theorem pure_b {d : Lengths} (h : Short d) {n : Nat} (hn : n < d.f)
    {w : List Edge} (eq : span d w = n*d.b) :
    w = List.replicate n Edge.b := by
  rw [span_count] at eq
  obtain ⟨ha,hb,hc⟩ := h.b hn eq
  clear eq hn
  induction w generalizing n with
  | nil => simp at hb; simp [← hb]
  | cons e t ih =>
    cases e <;> simp at ha hb hc
    subst n
    rw [List.replicate_succ]
    exact congrArg (List.cons Edge.b) (ih ha rfl hc)

/-- At scale k=f the unused length after removing ONE c suffices. -/
theorem no_b_on_c {d : Lengths} (h : Short d) {k : Nat} (hk : k ≤ d.f)
    {w : List Edge} (eq : span d w = k*d.c) (someC : Edge.c ∈ w)
    (pos : 0 < k) : Edge.b ∉ w := by
  rw [span_count] at eq
  have hc := List.count_pos_iff.mpr someC
  have red : total d (w.count .a) (w.count .b) (w.count .c - 1) = (k-1)*d.c := by
    unfold total at *
    rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
    have := Nat.mul_le_mul_right d.c hc
    simp only [Nat.one_mul] at this
    omega
  have zero := h.c (by omega) red
  intro hb
  have := List.count_pos_iff.mpr hb
  omega

/-- A list of complete edges, starting with c, cannot end at a short a-level. -/
theorem no_cut {d : Lengths} (h : Short d) {j : Nat} (hj : j < d.f)
    (tail : List Edge) : span d (.c :: tail) ≠ j*d.a := by
  intro eq
  rw [span_count] at eq
  have bad := (h.a hj eq).2.2
  simp at bad

/-- A strict crossing on an actual finite bank, with both endpoints explicit. -/
def Crosses (d : Lengths) (w : List Edge) (p : Nat) : Prop :=
  ∃ l e r, w = l ++ e :: r ∧ span d l < p ∧ p < span d l + length d e

theorem split_bank (d : Lengths) (w : List Edge) (p : Nat) (hw : p ≤ span d w) :
    (∃ l r, w = l ++ r ∧ span d l = p) ∨ Crosses d w p := by
  induction w generalizing p with
  | nil =>
    simp [span] at hw
    exact .inl ⟨[],[],rfl,by simp [span,hw]⟩
  | cons e t ih =>
    have step (x : Edge) (xs : List Edge) :
        span d (x :: xs) = length d x + span d xs := by simp [span]
    rw [step] at hw
    by_cases hz : p = 0
    · exact .inl ⟨[],e::t,rfl,by simp [span,hz]⟩
    by_cases h : p < length d e
    · exact .inr ⟨[],e,t,rfl,by simp [span]; omega,by simpa [span] using h⟩
    rcases ih (p-length d e) (by omega) with ⟨l,r,he,hl⟩ | ⟨l,v,r,he,hl,hr⟩
    · exact .inl ⟨e::l,r,by simp [he],by rw [step]; omega⟩
    · exact .inr ⟨e::l,v,r,by simp [he],by rw [step]; omega,by rw [step]; omega⟩

theorem forced_crossing {d : Lengths} (h : Short d) {j : Nat}
    (hj : j < d.f) (pos : 0 < j*d.a) {t : List Edge}
    (hw : j*d.a ≤ span d (.c :: t)) : Crosses d (.c :: t) (j*d.a) := by
  rcases split_bank d _ _ hw with ⟨l,r,he,hl⟩ | cross
  · cases l with
    | nil => simp [span] at hl; omega
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at he
      rw [← he.1] at hl
      exact False.elim (no_cut h hj xs hl)
  · exact cross

end Rows
