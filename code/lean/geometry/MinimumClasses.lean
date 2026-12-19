/- The finite part of D01. The geometric derivation of the nine pairs
   is an input. Class H_j is coded by 2*j, K_j by 2*j+1.
   Arbitrary integer codes are permitted, with no global band. -/
namespace MinimumClasses

def Covers (s : List Int) : Prop :=
  (0 ∈ s ∨ 1 ∈ s) ∧ (6 ∈ s ∨ 7 ∈ s) ∧
  (0 ∈ s ∨ -1 ∈ s) ∧ (4 ∈ s ∨ 3 ∈ s) ∧ (8 ∈ s ∨ 7 ∈ s) ∧
  (2 ∈ s ∨ 5 ∈ s) ∧ (6 ∈ s ∨ 1 ∈ s) ∧
  (0 ∈ s ∨ -5 ∈ s) ∧ (12 ∈ s ∨ 7 ∈ s)

def candidates : List (List Int) :=
  [[0,7,3,2,1], [0,7,4,2,1], [0,7,3,5,1], [0,7,4,5,1],
   [0,7,3,2,6], [0,7,4,2,6], [0,7,3,5,6], [0,7,4,5,6]]

private theorem pick {x y : Int} {s : List Int} (h : x ∈ s ∨ y ∈ s) :
    ∃ a ∈ s, a = x ∨ a = y := by
  rcases h with hx | hy
  · exact ⟨x, hx, Or.inl rfl⟩
  · exact ⟨y, hy, Or.inr rfl⟩

theorem at_least_five {s : List Int} (h : Covers s) : 5 ≤ s.length := by
  obtain ⟨_, _, h₁, h₂, h₃, h₄, h₅, _, _⟩ := h
  obtain ⟨a, ha, ea⟩ := pick h₁
  obtain ⟨b, hb, eb⟩ := pick h₂
  obtain ⟨c, hc, ec⟩ := pick h₃
  obtain ⟨d, hd, ed⟩ := pick h₄
  obtain ⟨e, he, ee⟩ := pick h₅
  have sub : [a,b,c,d,e] ⊆ s := by simp [List.cons_subset, ha, hb, hc, hd, he]
  have nd : [a,b,c,d,e].Nodup := by simp; omega
  exact nd.length_le_of_subset sub

private theorem full {s t : List Int} (sub : t ⊆ s) (nd : t.Nodup)
    (len : s.length = t.length) : s ⊆ t := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  have more := (List.nodup_cons.mpr ⟨hn, nd⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨hx, sub⟩)
  simp [len] at more
  omega

theorem candidates_valid {t : List Int} (ht : t ∈ candidates) :
    t.Nodup ∧ t.length = 5 ∧ Covers t := by
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Covers]

theorem five_iff {s : List Int} (nd : s.Nodup) (len : s.length = 5) :
    Covers s ↔ ∃ t ∈ candidates, s.Perm t := by
  constructor
  · intro h
    obtain ⟨_, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
    obtain ⟨a, ha, ea⟩ := pick h₁
    obtain ⟨c, hc, ec⟩ := pick h₃
    obtain ⟨b, hb, eb⟩ := pick h₂
    obtain ⟨d, hd, ed⟩ := pick h₄
    obtain ⟨e, he, ee⟩ := pick h₅
    have sub : [a,c,b,d,e] ⊆ s := by simp [List.cons_subset, ha, hb, hc, hd, he]
    have distinct : [a,c,b,d,e].Nodup := by simp; omega
    have all := full sub distinct len
    have av : a = 0 := by
      have hh := h₆.imp (@all 0) (@all (-5))
      simp at hh
      omega
    have cv : c = 7 := by
      have hh := h₇.imp (@all 12) (@all 7)
      simp at hh
      omega
    refine ⟨[a,c,b,d,e], ?_, (List.perm_ext_iff_of_nodup nd distinct).mpr ?_⟩
    · subst a; subst c
      rcases eb with rfl|rfl <;> rcases ed with rfl|rfl <;>
        rcases ee with rfl|rfl <;> decide
    · exact fun x => ⟨@all x, @sub x⟩
  · rintro ⟨t, ht, perm⟩
    have ht' := (candidates_valid ht).2.2
    unfold Covers at *
    simpa only [perm.mem_iff] using ht'

def mask (s : List Int) : Nat := (s.map (fun x => 2^x.toNat)).sum

theorem eight_masks :
    candidates.map mask = [143,151,171,179,205,213,233,241] := by
  decide

private theorem same_sum {u v : List Nat} (p : u.Perm v) : u.sum = v.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem mask_of_five {s : List Int} (nd : s.Nodup) (len : s.length = 5)
    (h : Covers s) : mask s ∈ [143,151,171,179,205,213,233,241] := by
  obtain ⟨t, ht, perm⟩ := (five_iff nd len).mp h
  have eq : mask s = mask t := by
    unfold mask
    exact same_sum (perm.map (fun (x : Int) => (2 : Nat)^x.toNat))
  rw [← eight_masks, eq]
  exact List.mem_map.mpr ⟨t, ht, rfl⟩

#print axioms candidates_valid
#print axioms mask_of_five
#print axioms at_least_five
#print axioms five_iff
#print axioms eight_masks
end MinimumClasses
