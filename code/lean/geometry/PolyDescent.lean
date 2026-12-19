import GridFrame

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
variable {d : Lengths} (F : Frame R d) (L : List (Tile R)) (D : Diagram)

/-- Replace only the old far relation. No assumption on D.far. -/
def traced : Diagram :=
  { D with
    far := fun r m j w =>
      D.reversed r m ∧ 0 < j ∧ j ≤ m ∧ Chain D r m j ∧
      Walk L (along F r m) d 0 w }

def Gaps (D : Diagram) (r m j : Nat) :=
  ∀ i, 0 < i → i < m-(j-1) → D.ordinary (r+(j-1)) i

/-- Assumptions still needed from the triangle model. The two supplies
    are pointwise. Neither supplies a partition or an end condition. -/
structure Inputs : Prop where
  pack : Packing L
  fits : Fits L
  truncateRow : ∀ {r n i}, D.row r n → i ≤ n → D.row r i
  gap : ∀ {r n i}, D.row r n → 0 < i → i < n →
    D.ordinary r i ∨ D.reversed r i
  lift : ∀ {r n}, D.floor r n (List.replicate n Edge.b) → D.row r n
  first : ∀ {r m}, D.reversed r m → Piece L (along F r m) d 0 .c
  alongSupply : ∀ {r m j}, D.reversed r m → 0 < j → j ≤ m → Chain D r m j →
    Supply L (along F r m) d (j*d.a)
  levelSupply : ∀ {r m j}, D.reversed r m → 0 < j → j < m → Chain D r m j →
    Gaps D r m j → Supply L (level F (r+j)) d ((m-j)*d.b)
  recordFloor : ∀ {r m j w}, D.reversed r m → 0 < j → j < m → Chain D r m j →
    Gaps D r m j → Walk L (level F (r+j)) d 0 w → span d w = (m-j)*d.b →
    D.floor (r+j) (m-j) w

variable {F L D}

theorem close_banks (h : Inputs F L D) : Local d (traced F L D) where
  truncateRow := h.truncateRow
  gap := h.gap
  lift := h.lift
  bank := by
    intro r m j rev pos le chain
    obtain ⟨t,walk,len⟩ := far_word h.pack (h.alongSupply rev pos le chain) (h.first rev)
    exact ⟨t,⟨rev,pos,le,chain,walk⟩,len⟩
  wall := by
    intro r m j w far
    exact wall h.fits rfl (last_node F r m) far.2.2.2.2
  stop := by
    intro r m j w far lt cross gaps
    obtain ⟨rev,pos,le,chain,walk⟩ := far
    obtain ⟨u,ok,len⟩ := stopped_word h.pack h.fits rfl rfl (origin F (r+j))
      (node F r m j le) walk cross (h.levelSupply rev pos lt chain gaps)
    exact ⟨u,h.recordFloor rev pos lt chain gaps ok len,len⟩

theorem no_reversal (sh : Short d) (pa : 0 < d.a) (h : Inputs F L D)
    {r m n : Nat} (hm : 0 < m) (small : m < d.f) (row : D.row r n)
    (internal : m < n) : ¬ D.reversed r m :=
  descent sh pa (close_banks h) m hm small row internal

theorem rows_of_inputs (sh : Short d) (pa : 0 < d.a) (h : Inputs F L D)
    {k : Nat} (cap : Caps d D k) (bound : k ≤ d.f) (r : Nat) (hr : r < k) :
    D.row r (k-r) ∧ ∀ i, 0 < i → i < k-r → D.ordinary r i := by
  have cap' : Caps d (traced F L D) k := ⟨cap.start,cap.peel⟩
  exact grid_rows sh pa (close_banks h) cap' bound r hr

end Seam
