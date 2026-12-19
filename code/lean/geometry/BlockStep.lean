import BlockDiagonal

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t : R} {i j r n s : Nat}

variable {K : R}

/-- The selected run supplies complete edges and a stop at its far end. -/
structure Run (L : List (Tile R)) (n : Nat) : Prop where
  first : direct (0:R) 0 ∈ L
  base : ∀ i, i < n → ∃ T ∈ L, Full T (X R i 0) horizontal 1
  stop : inverse ((n-1:Nat):R) 0 ∉ L

theorem base_choice (pack : Packing L) (sh : Shaped tileSize L)
    (norm : Canonical L) (gate : Gate L p horizontal)
    (lt : T ∈ L) (a : AtSide tileSize T p horizontal 1 w f g h) :
    direct p.1 p.2 ∈ L := by
  obtain ⟨x,⟨et,ey⟩|⟨et,ey⟩⟩ := h_options a (horizontal_bound a pack sh lt gate)
  · have m := a.marked
    rw [show w = (p.1,p.2+1) by cases w; simp only [Prod.mk.injEq] at *;grind,
      show move p horizontal 1 = (p.1+1,p.2) by
        simp only [move,horizontal,Prod.mk.injEq];grind] at m
    rw [← norm.lower lt m];exact lt
  · have := OrderedRing.zero_lt_one (R:=R)
    grind


theorem Band.gate (b : Band L s r) (le : r ≤ s) (hj : j < r) :
    Gate L (X R (s-j) j) horizontal := by
  apply inverse_gate _ rfl
  have step : ((s-j:Nat):R) = ((s-j-1:Nat):R)+1 := by
    rw [← Semiring.natCast_succ,show s-j-1+1 = s-j by omega]
  simp only [X,step,show ((s-j-1:Nat):R)+1-1 = ((s-j-1:Nat):R) by grind]
  exact b j hj

theorem advance (h : Scene L K) (run : Run L n) (b : Band L s r)
    (lo : 1 ≤ r) (le : r ≤ s) (bound : s ≤ n) :
    s < n ∧ direct (s:R) 0 ∈ L := by
  have lt : s < n := by
    by_cases eq : s = n
    · subst s; exact False.elim (run.stop (by simpa [Semiring.natCast_zero] using b 0 lo))
    omega
  have gate := b.gate le (j:=0) lo
  rw [Nat.sub_zero] at gate
  obtain ⟨T,ltT,full⟩ := run.base s lt
  obtain ⟨w,f,g,a,u⟩ := cut_side (.inl rfl) h.shape ltT full (gate.hcut h.pack h.shape)
  exact ⟨lt,by simpa [X,Semiring.natCast_zero] using base_choice h.pack h.shape h.norm gate ltT u⟩

theorem visit (h : Scene L K) (b : Band L s r) (le : r ≤ s)
    (room : (s:R) < K) (lo : 1 ≤ j) (hi : j ≤ r)
    (gate : Gate L (X R (s-j) j) horizontal) :
    direct ((s-j:Nat):R) (j:R) ∈ L ∨ Exchange L (X R (s-j) j) := by
  have space : Room K (X R (s-j) j) horizontal := by
    refine ⟨OrderedRing.natCast_nonneg,OrderedRing.natCast_nonneg,?_,.inl rfl⟩
    simp only [X,← Semiring.natCast_add,Nat.sub_add_cancel (show j ≤ s by omega)]
    exact room
  have bot := b (j-1) (by omega)
  rw [show s-(j-1)-1 = s-j by omega] at bot
  have support := inverse_support bot (Std.le_refl (0:R)) OrderedRing.zero_lt_one
  rw [← Semiring.natCast_succ,show j-1+1=j by omega,
    show ((s-j:Nat):R)+0=((s-j:Nat):R) by grind] at support
  obtain ⟨T,lt,start⟩ := starts h.pack (h.regular (.inl rfl)) (h.covered space)
    (backed_of_support support) (gate.hcut h.pack h.shape)
  obtain ⟨t,w,f,g,c,u⟩ := at_start (h.shape T lt) (.inl rfl) start
  exact (upper_choice h.pack h.shape h.norm gate lt u).imp_left And.left

/-- Visit the new vertices in order. Only the first missing direct tile
    matters. The last vertex needs a separate gate only for grid growth. -/
theorem extend (h : Scene L K) (run : Run L n) (patch : Patch L s r)
    (lo : 1 ≤ r) (le : r ≤ s) (hi : r ≤ 3) (bound : s ≤ n)
    (g : Gate L (X R (s-r) r) back) (m : Nat) (size : m ≤ r+1)
    (top : m = r+1 → s = r)
    (last : m = r+1 → Gate L (X R (s-r) r) horizontal) :
    s < n ∧ (Patch L (s+1) m ∨ ∃ j, 1 ≤ j ∧ j < m ∧ Trap L (s+1) j (s-j)) := by
  have b : Band L s r := fill_band h patch le hi g
  obtain ⟨lt,bottom⟩ := advance h run b lo le bound
  refine ⟨lt,?_⟩
  have build (k : Nat) (small : k ≤ m)
      (row : ∀ j : Nat, j < k → direct ((s-j:Nat):R) (j:R) ∈ L) :
      Patch L (s+1) k := by
    have tight : m ≤ r ∨ s = r := by by_cases u : m = r+1;exact .inr (top u);exact .inl (by omega)
    constructor
    · intro i j hj sum
      by_cases eq : i+j=s
      · rw [show i=s-j by omega];exact row j hj
      exact patch.1 _ _ (by omega) (by omega)
    · intro i j hj sum
      by_cases eq : i+j+1=s
      · rw [show i=s-j-1 by omega];exact b j (by omega)
      exact patch.2 _ _ (by omega) (by omega)
  by_cases all : ∀ j : Nat, j < m → direct ((s-j:Nat):R) (j:R) ∈ L
  · exact .inl (build m (by omega) all)
  classical
  have missing : ∃ j : Nat, j < m ∧ direct ((s-j:Nat):R) (j:R) ∉ L := by
    apply Classical.byContradiction;intro no
    exact all (fun j hj => Classical.byContradiction fun bad => no ⟨j,hj,bad⟩)
  have least (k : Nat) (hk : k < m) (bad : direct ((s-k:Nat):R) (k:R) ∉ L) :
      ∃ j, 1 ≤ j ∧ j < m ∧ Trap L (s+1) j (s-j) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have pos : 1 ≤ k := by
        cases k with
        | zero => exact False.elim (bad (by rw [Nat.sub_zero,Semiring.natCast_zero];exact bottom))
        | succ => omega
      have gate : Gate L (X R (s-k) k) horizontal := by
        by_cases eq : k=r
        · rw [eq];exact last (by omega)
        exact b.gate le (by omega)
      rcases visit h b le (g.room h le) pos (by omega) gate with ok|ex
      · exact False.elim (bad ok)
      by_cases earlier : ∃ j : Nat, j < k ∧ direct ((s-j:Nat):R) (j:R) ∉ L
      · obtain ⟨j,hj,no⟩ := earlier
        exact ih j hj (by omega) no
      exact ⟨k,pos,hk,build k (by omega) (fun j hj => Classical.byContradiction
        fun no => earlier ⟨j,hj,no⟩),ex⟩
  obtain ⟨k,hk,no⟩ := missing
  exact .inr (least k hk no)

end Forced
