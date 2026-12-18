/- Finite arithmetic used in Sections 5 and 7. Lean core suffices. -/
namespace Boundary423

theorem apex_distances (i j : Nat) (hi : i ≤ 3) (hj : j ≤ 3) (h : 0 < i+j) :
    15*i+16*j ∈ [15,16,30,31,32,45,46,47,48,61,62,63,77,78,93] := by
  have hi' : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hi' with h0|h0|h0|h0 <;> rcases hj' with h1|h1|h1|h1 <;> omega

theorem corner_distances (m j : Nat) (hb : j = 0 ∨ 4 ≤ m)
    (ht : 16+4*m+15*j ≤ 50) :
    16+4*m+15*j ∈ [16,20,24,28,32,36,40,44,47,48] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 := by omega
  have hj : j=0 ∨ j=1 := by omega
  rcases hm with h0|h0|h0|h0|h0|h0|h0|h0|h0 <;> rcases hj with h1|h1 <;> omega

theorem late_prefix (u t x y z : Nat) (hu : u ∈ [65,69,73,77])
    (ht : t ∈ [64,68,72,76]) (h : u = t+4*x+15*y+16*z) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ht
  omega

/-- D02 assumes the support reduction and the even sum of B. -/
theorem contact_bound (b₂ b₄ l₂ l₄ : Int) (sum : b₂+b₄ = 12)
    (h₂ : 15*b₂ ≤ l₂) (h₄ : 15*b₄ ≤ l₄) : 180 ≤ l₂+l₄ := by
  omega

/-- The arithmetic alternative in D03 after congruences and total length. -/
theorem leg_counts (u v : Nat) (hu : u % 4 = 0) (hv : v % 4 = 0)
    (sum : u+v = 12) (left : 15*u+16 ≤ 192) (right : 15*v+16 ≤ 192) :
    (u = 4 ∧ v = 8) ∨ (u = 8 ∧ v = 4) := by
  omega

#print axioms apex_distances
#print axioms corner_distances
#print axioms late_prefix
#print axioms contact_bound
#print axioms leg_counts
end Boundary423
