import GridSupply

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} (F : Frame R d) (L : List (Tile R)) (k : Nat)

/-- Concrete support used by the induction. Arbitrary supported
    fragments need not have this specific lower row of inverse tiles. -/
def supported (L : List (Tile R)) (r n : Nat) :=
  r = 0 ∨ ∀ x : Nat, x < n → inverse (x:R) ((r-1:Nat):R) ∈ L

/-- Canonical face lists for placements. Gap i is above the unit
    interval [i-1,i]. The second branch records only the c-side
    consequence needed from a reversed tile. -/
def diagram : Diagram where
  row r n := r+n ≤ k ∧ (∀ x : Nat, x < n → direct (x:R) (r:R) ∈ L) ∧ supported L r n
  ordinary r i := inverse ((i-1:Nat):R) (r:R) ∈ L
  reversed r m := r+m < k ∧ Piece L (along F r m) d 0 .c
  floor r n w := r+n ≤ k ∧ Walk L (level F r) d 0 w ∧ span d w = n*d.b ∧
    supported L r n
  far _ _ _ _ := False

/-- Metric identifies full edges at starts. The gap dichotomy and
    orientation of upper b-edges are separate geometric obligations. -/
structure Rules : Prop where
  alongMetric : ∀ r m, Metric L (along F r m) d
  levelMetric : ∀ r, Metric L (level F r) d
  gap : ∀ {r n i}, (diagram F L k).row r n → 0 < i → i < n →
    (diagram F L k).ordinary r i ∨ (diagram F L k).reversed r i
  lift : ∀ {r n}, (diagram F L k).floor r n (List.replicate n Edge.b) →
    (diagram F L k).row r n

variable {F L k}

theorem concrete_inputs (t : Tiling L (k:R)) (h : Rules F L k) :
    Inputs F L (diagram F L k) where
  pack := t.pack
  fits := t.fits
  truncateRow := by
    intro r n i row le
    refine ⟨Nat.le_trans (Nat.add_le_add_left le _) row.1,
      fun x lt => row.2.1 x (Nat.lt_of_lt_of_le lt le),?_⟩
    exact row.2.2.imp_right fun below x lt => below x (Nat.lt_of_lt_of_le lt le)
  gap := h.gap
  lift := h.lift
  first := fun rev => rev.2
  alongSupply := by
    intro r m j rev _ le chain
    apply along_cells t (h.alongMetric r m) rev.1 le
    intro q hq
    exact (chain q hq).2.1 (m-q-1) (by omega)
  levelSupply := by
    intro r m j rev hj lt _ gaps
    have room := rev.1
    rw [show r+j = r+(j-1)+1 by omega]
    apply level_cells t (h.levelMetric _) (by omega)
    intro q hq
    exact gaps (q+1) (by omega) (by omega)
  recordFloor := by
    intro r m j w rev hj lt _ gaps walk len
    have room := rev.1
    refine ⟨by omega,walk,len,.inr ?_⟩
    intro q hq
    rw [show r+j-1 = r+(j-1) by omega]
    exact gaps (q+1) (by omega) (by omega)

theorem ordinary_gap (sh : Short d) (pa : 0 < d.a)
    (t : Tiling L (k:R)) (h : Rules F L k) {r n i : Nat}
    (row : (diagram F L k).row r n) (pos : 0 < i) (lt : i < n) (small : i < d.f) :
    inverse ((i-1:Nat):R) (r:R) ∈ L :=
  (h.gap row pos lt).resolve_right (no_reversal sh pa (concrete_inputs t h) pos small row lt)

/-- Conditional placement theorem. No abstract row or far predicate
    remains in the conclusion. -/
theorem placements (sh : Short d) (pa : 0 < d.a) (t : Tiling L (k:R))
    (h : Rules F L k) (caps : Caps d (diagram F L k) k) (bound : k ≤ d.f)
    (r x : Nat) (inside : r+x < k) :
    direct (x:R) (r:R) ∈ L ∧ (r+x+1 < k → inverse (x:R) (r:R) ∈ L) := by
  obtain ⟨row,gaps⟩ := rows_of_inputs sh pa (concrete_inputs t h) caps bound r (by omega)
  exact ⟨row.2.1 x (by omega), fun _ => gaps (x+1) (by omega) (by omega)⟩

end Seam
