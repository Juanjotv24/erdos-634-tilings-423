import EdgeWalk

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
variable {L : List (Tile R)} {d : Lengths} {A B : Track R}
  {i n : Nat} {w : List Edge}

def Fits (L : List (Tile R)) := ∀ T ∈ L, ∀ p, Closed T p → 0 ≤ p.1

theorem left_stop (fits : Fits L) (hor : A.dir = horizontal)
    (start : (point A 0).1 = 0) : Cut L A 0 := by
  rintro ⟨T,lt,⟨l,r,s,h,hl,_,_,left,_,_⟩,_⟩
  have x := fits T lt _ left
  rw [hor] at x
  simp only [move,horizontal,start] at x
  grind

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Walk.bound (fits : Fits L) (walk : Walk L A d i w)
    (base : 0 ≤ (point A i).1) : 0 ≤ (point A (i+span d w)).1 := by
  induction w generalizing i with
  | nil => simpa [span] using base
  | cons e t ih =>
    obtain ⟨⟨T,lt,edge⟩,tail⟩ := walk
    have right := fits T lt _ edge.right
    rw [← point_add] at right
    simpa only [span,List.map_cons,List.sum_cons,Nat.add_assoc] using ih tail right

theorem wall (fits : Fits L) (diag : A.dir = diagonal)
    (endX : (point A n).1 = 0) (walk : Walk L A d 0 w) : span d w ≤ n := by
  have h : ∀ i, (point A i).1 = A.origin.1 - dist A i := by
    intro i
    simp only [point,move,diag,diagonal]
    grind
  have start : 0 ≤ (point A 0).1 := by
    by_cases z : n = 0
    · subst n; rw [endX]; exact Std.le_refl _
    have := dist_mono A (show 0 < n by omega)
    rw [h] at endX
    rw [h]
    grind
  have x := Walk.bound fits walk start
  rw [Nat.zero_add,h] at x
  rw [h] at endX
  by_cases bad : n < span d w
  · have := dist_mono A bad
    grind
  omega

theorem far_word (pack : Packing L) (supply : Supply L A d n)
    (first : Piece L A d 0 .c) :
    ∃ t, Walk L A d 0 (.c::t) ∧ n ≤ span d (.c::t) := by
  obtain ⟨w,ok,len,_⟩ := reach pack supply _ (Piece.stop pack first)
  refine ⟨w,⟨first,ok⟩,?_⟩
  simpa only [span,List.map_cons,List.sum_cons,Nat.zero_add] using len

/-- The diagonal crossing prevents overshoot, and the wall prevents
    a side already in progress at the left endpoint. -/
theorem stopped_word (pack : Packing L) (fits : Fits L) (diag : A.dir = diagonal)
    (hor : B.dir = horizontal) (start : (point B 0).1 = 0)
    (meet : point A i = point B n) (walk : Walk L A d 0 w)
    (crossing : Crosses d w i) (supply : Supply L B d n) :
    ∃ u, Walk L B d 0 u ∧ span d u = n := by
  have cross := walk.cross crossing
  rw [Nat.zero_add,meet,diag] at cross
  have cut : Cut L B n := by
    unfold Cut
    rw [hor]
    exact diagonal_stops pack cross
  obtain ⟨u,ok,_,tight⟩ := reach pack supply 0 (left_stop fits hor start)
  exact ⟨u,ok,by simpa using tight cut (Nat.zero_le n)⟩

end Seam
