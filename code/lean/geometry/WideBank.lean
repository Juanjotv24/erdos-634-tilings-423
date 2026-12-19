import GapCases

namespace Rows

/-- Both b and c prevent a short a-cut. The other end of the
    corner does not enter the calculation. -/
theorem crossing_non_a {d : Lengths} (sh : Short d) {j : Nat} (small : j < d.f)
    (pos : 0 < j*d.a) {e : Edge} (ne : e ≠ .a) {tail : List Edge}
    (len : j*d.a ≤ span d (e::tail)) : Crosses d (e::tail) (j*d.a) := by
  rcases split_bank d _ _ len with ⟨l,r,he,hl⟩|cross
  · cases l with
    | nil => simp [span] at hl; omega
    | cons x xs =>
      simp only [List.cons_append,List.cons.injEq] at he
      rw [← he.1,span_count] at hl
      have zero := (sh.a small hl).2
      cases e <;> simp_all
  · exact cross

end Rows

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}

theorem non_a_walk {D : Track R} {e : Edge} {j : Nat}
    (sh : Short d) (pa : 0 < d.a) (hj : 0 < j) (small : j < d.f)
    (pack : Packing L) (supply : Supply L D d (j*d.a))
    (ne : e ≠ .a) (first : Piece L D d 0 e) :
    ∃ w, Walk L D d 0 w ∧ Crosses d w (j*d.a) := by
  obtain ⟨w,ok,len,_⟩ := reach pack supply _ (Piece.stop pack first)
  refine ⟨e::w,⟨first,ok⟩,crossing_non_a sh small (Nat.mul_pos hj pa) ne ?_⟩
  simpa only [span,List.map_cons,List.sum_cons,Nat.zero_add] using len

theorem wide_alternative (geo : Geometry R d) (tiles : Dissection d L k)
    (norm : Canonical L) {r n i : Nat}
    (row : (diagram F L k).row r n) (pos : 0 < i) (lt : i < n) :
    (diagram F L k).ordinary r i ∨
    ∃ e : Edge, e ≠ .a ∧ Piece L (along F r i) d 0 e := by
  rcases gap_cases geo tiles norm row pos lt with (ordinary|rev)|alpha
  · exact .inl ordinary
  · exact .inr ⟨.c,by decide,rev.2⟩
  · obtain ⟨T,ltT,t,w,f,g,h,a,base,_⟩ := alpha
    have eq := diagonal_scale (m:=d.b) (p:=((i:R),(r:R))) F a.full.pos base
    refine .inr ⟨.b,by decide,T,ltT,?_⟩
    have z : point (along F r i) 0 = ((i:R),(r:R)) := by
      simp only [point,move,along,dist,Semiring.natCast_zero,Prod.mk.injEq];grind
    rw [z]
    have full := a.full
    rw [eq] at full
    exact full

theorem crossing_chain (sh : Short d) (pa : 0 < d.a)
    (tiles : Dissection d L k) {r m j : Nat} (room : r+m < k)
    (hj : 0 < j) (le : j ≤ m) (small : m < d.f)
    (chain : Chain (diagram F L k) r m j)
    {e : Edge} (ne : e ≠ .a) (first : Piece L (along F r m) d 0 e) :
    ∃ w, Walk L (along F r m) d 0 w ∧ Crosses d w (j*d.a) := by
  apply non_a_walk sh pa hj (by omega) tiles.pack _ ne first
  apply along_cells tiles.tiling (along_metric tiles.shape F r m) room le
  intro q hq
  exact (chain q hq).2.1 (m-q-1) (by omega)

end Seam
