import Growth
namespace Block

/-- Count by units of four on the left. At the final unit only q=3
    is possible, because a nonempty right suffix cannot consist of b's. -/
def starts (cap : Nat) : List Nat :=
  (List.range cap).flatMap fun i =>
    (if i+1 = cap then [3] else [0,1,2,3]).map fun q => 4*(i+1)+15*q

theorem member {p q cap : Nat} (lo : 0 < p) (hi : p ≤ cap) (hq : q ≤ 3)
    (last : p = cap → q = 3) : 4*p+15*q ∈ starts cap := by
  apply List.mem_flatMap.mpr
  refine ⟨p-1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨q,?_,?_⟩⟩
  · split <;> simp <;> omega
  · omega

def trapezoids := [4,8,12,19,23,27,34,38,42,49,53,57,61]
def initial := [4,8,19,23,24,28,34,38,39,43,49,53,54,58]
def leftEnd := [12,27,42,57]
def rightEnd := [20,35,50]
def rejected := initial ++ leftEnd ++ rightEnd
def remaining := [16,31,46,61,65,69,73,77]

theorem finite_checks :
    (starts 4).length = 13 ∧ (starts 8).length = 29 ∧
    (starts 4).all (fun u => trapezoids.contains u) = true ∧
    (starts 8).filter (fun u => !(rejected.contains u)) = remaining := by
  decide

/-- "exT" and "exG" are the exact inputs required from the separate
    geometric certificates. This file does not verify those certificates. -/
theorem conditional_block {n p q h t : Nat} {G : Nat → Prop} {T : Nat → Nat → Nat → Prop}
    (rules : Rules n G T) (base : Base n p q h t)
    (exT : 4*p+15*q ∈ trapezoids → ¬ T 5 1 0)
    (exG : 4*p+15*q ∈ rejected → ¬ G 4) :
    G 4 ∧ 4*p+15*q ∈ remaining := by
  obtain ⟨cnt,lo,hi,alt⟩ := inventory rules base
  obtain ⟨_,first,last,metric⟩ := base
  have grid : G 4 := by
    rcases alt with grid | ⟨eq,tr⟩
    · exact grid
    · have h4 : 4*p+15*q ∈ starts 4 := member first (by omega) (by omega) (by omega)
      have covered := List.all_eq_true.mp finite_checks.2.2.1 _ h4
      exact False.elim (exT (by simpa using covered) tr)
  refine ⟨grid, ?_⟩
  rw [← finite_checks.2.2.2]
  apply List.mem_filter.mpr
  refine ⟨member first (by omega) (by omega) (by omega),?_⟩
  have notRejected : 4*p+15*q ∉ rejected := fun h => exG h grid
  simpa using notRejected

end Block
