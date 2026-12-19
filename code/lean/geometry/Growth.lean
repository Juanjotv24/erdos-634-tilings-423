import Banks

namespace Block
open Rows

/-- A prefix ending exactly at the point, starting at the bank origin. -/
def Cut (w : List Edge) (p : Nat) : Prop :=
  ∃ l r, w = l ++ r ∧ span fixed l = p

theorem first_edge {x : Edge} {xs : List Edge} {p : Nat}
    (pos : 0 < p) (cut : Cut (x :: xs) p) :
    ∃ ys, span fixed (x :: ys) = p := by
  obtain ⟨l,r,he,hl⟩ := cut
  cases l with
  | nil => simp [span] at hl; omega
  | cons y ys =>
    simp only [List.cons_append,List.cons.injEq] at he
    rw [← he.1] at hl
    exact ⟨ys,hl⟩

theorem grid_cross {w : Nat} (lo : 0 < w) (hi : w ≤ 3)
    {x : Edge} (nonB : x ≠ .b) {xs : List Edge}
    (reaches : 15*w ≤ span fixed (x :: xs)) :
    Crosses fixed (x :: xs) (15*w) := by
  rcases split_bank fixed _ _ reaches with cut|cross
  · obtain ⟨ys,hy⟩ := first_edge (by omega) cut
    have q : x::ys = List.replicate w Edge.b :=
      pure_b fixed_short (by change w < 4; omega) (by rw [hy]; exact Nat.mul_comm 15 w)
    cases w with
    | zero => omega
    | succ w => simp [List.replicate_succ,nonB] at q
  · exact cross

theorem witness_distance {d : Nat} (lo : 0 < d) {xs : List Edge}
    (cut : Cut (.b :: xs) (16*d)) : 4 ≤ d := by
  obtain ⟨ys,hy⟩ := first_edge (by omega) cut
  by_cases hd : d < 4
  · have eq : span fixed (.b::ys) = d*fixed.c := by
      rw [hy]; exact Nat.mul_comm 16 d
    rw [span_count] at eq
    have bad := fixed_short.c (j:=d) hd eq
    simp at bad
  · omega

/-- Local transitions extracted from Section 6. Geometric realization
    of the predicates and proof of the transitions remain separate tasks.
    The second branch of grow is the first interchange. extend permits
    both persistence of the witness and a new interchange at a lower row. -/
structure Rules (n : Nat) (G : Nat → Prop) (T : Nat → Nat → Nat → Prop) : Prop where
  start : G 1
  gridBank : ∀ w, G w → 1 ≤ w → w ≤ 3 →
    ∃ x xs, x ≠ Edge.b ∧ 15*w ≤ span fixed (x :: xs) ∧
      (Crosses fixed (x :: xs) (15*w) →
        w < n ∧ (G (w+1) ∨ ∃ j, 1 ≤ j ∧ j ≤ w ∧ T (w+1) j (w-j)))
  top : ∀ s r i, T s r i → 1 ≤ r → r ≤ 3 → r+i < s →
    ∃ xs, 16*(s-r-i) ≤ span fixed (.b :: xs) ∧
      (Crosses fixed (.b :: xs) (16*(s-r-i)) →
        s < n ∧ (T (s+1) r i ∨ ∃ j, 1 ≤ j ∧ j < r ∧ T (s+1) j (s-j)))

def Alternative (n : Nat) (G : Nat → Prop) (T : Nat → Nat → Nat → Prop) : Prop :=
  (4 ≤ n ∧ G 4) ∨ (∃ s r i, s ≤ n ∧ 1 ≤ r ∧ r ≤ 3 ∧ r+i+4 ≤ s ∧ T s r i)

variable {n : Nat} {G : Nat → Prop} {T : Nat → Nat → Nat → Prop}

/-- Well-founded induction on unused width. It is not necessary to
    assume any bound on the number of interchanges. -/
theorem follow (g : Rules n G T) (s r i : Nat) (tr : T s r i)
    (bound : s ≤ n) (lo : 1 ≤ r) (hi : r ≤ 3) (inside : r+i < s) :
    Alternative n G T := by
  obtain ⟨xs,reaches,advance⟩ := g.top s r i tr lo hi inside
  rcases split_bank fixed _ _ reaches with cut|cross
  · have h := witness_distance (d:=s-r-i) (by omega) cut
    exact .inr ⟨s,r,i,bound,lo,hi,by omega,tr⟩
  · obtain ⟨lt,step⟩ := advance cross
    rcases step with next | ⟨j,hj,hlt,next⟩
    · exact follow g (s+1) r i next lt lo hi (by omega)
    · exact follow g (s+1) j (s-j) next lt hj (by omega) (by omega)
termination_by n-s
decreasing_by all_goals omega

theorem grow (g : Rules n G T) (w : Nat) (grid : G w) (lo : 1 ≤ w)
    (hi : w ≤ 4) (bound : w ≤ n) : Alternative n G T := by
  by_cases done : w = 4
  · subst w; exact .inl ⟨bound,grid⟩
  obtain ⟨x,xs,nonB,reaches,next⟩ := g.gridBank w grid lo (by omega)
  obtain ⟨lt,step⟩ := next (grid_cross lo (by omega) nonB reaches)
  rcases step with larger | ⟨j,hj,le,change⟩
  · exact grow g (w+1) larger (by omega) (by omega) lt
  · exact follow g (w+1) j (w-j) change lt hj (by omega) (by omega)
termination_by 4-w
decreasing_by omega

theorem reduction (g : Rules n G T) (pos : 0 < n) :
    Alternative n G T := grow g 1 g.start (by decide) (by decide) pos

/-- A nonempty prefix begins with a or c. The units p and h count
    length 4, with each c outside the selected run counted four times. -/
structure Base (n p q h t : Nat) : Prop where
  positive : 0 < n
  first : 0 < p
  last : h = 0 → t = 0
  metric : 4*p + 15*q + 16*n + 4*h + 15*t = 141

theorem inventory {p q h t : Nat} (g : Rules n G T) (base : Base n p q h t) :
    q+t = 3 ∧ 4 ≤ n ∧ n ≤ 5 ∧ (G 4 ∨ (n = 5 ∧ T 5 1 0)) := by
  have alt := reduction g base.positive
  obtain ⟨pos,first,last,metric⟩ := base
  have four : 4 ≤ n := by
    rcases alt with a | ⟨s,r,i,hs,hr,_,hi,_⟩
    · exact a.1
    · omega
  have count : q+t=3 := by omega
  have five : n ≤ 5 := by omega
  refine ⟨count,four,five,?_⟩
  rcases alt with a | ⟨s,r,i,hs,hr,_,hi,tr⟩
  · exact .inl a.2
  · have es : s = 5 := by omega
    have er : r = 1 := by omega
    have ei : i = 0 := by omega
    subst s; subst r; subst i
    exact .inr ⟨by omega,tr⟩

end Block
