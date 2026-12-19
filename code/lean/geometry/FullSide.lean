import EdgeEnds

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

variable {T : Tile R} {p v : Point R} {L : List (Tile R)} {b : R}

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem slide (p v : Point R) (s t : R) :
    move (move p v s) v (t-s) = move p v t := by
  simp only [move,Prod.mk.injEq]
  grind

theorem interior_segment {l r s t h : R} (ls : l < t) (sr : t < r) (ht : 0 < h)
    (left : Closed T (move p v l)) (right : Closed T (move p v r))
    (above : Inside T (move (move p v s) up h)) : Across T (move p v t) v := by
  refine ⟨l-t,r-t,s-t,h,by grind,by grind,ht,?_,?_,?_⟩
  · rw [slide]; exact left
  · rw [slide]; exact right
  · rw [slide]; exact above

/-- Two closed endpoints on one supporting line and a downward
    slope at the far endpoint. A full side cannot continue to its right. -/
structure Full (T : Tile R) (p v : Point R) (b : R) : Prop where
  pos : 0 < b
  left : Closed T p
  right : Closed T (move p v b)
  line : ∃ f ∈ T, val f p = 0 ∧ slope f v = 0
  last : ∃ f ∈ T, val f (move p v b) = 0 ∧ slope f v < 0
  above : ∃ s h : R, 0 < h ∧ Inside T (move (move p v s) up h)

theorem Full.middle (lt : T ∈ L) (a : Full T p v b)
    {t : R} (pos : 0 < t) (ltb : t < b) : Through L (move p v t) v := by
  obtain ⟨s,h,ht,inside⟩ := a.above
  have zero : move p v 0 = p := by simp only [move]; cases p; grind
  have left := a.left
  obtain ⟨f,hf,z,flat⟩ := a.line
  refine ⟨T,lt,interior_segment pos ltb ht (by rw [zero];exact left) a.right inside,
    f,hf,?_⟩
  rw [travel,z,flat]
  grind

/-- Overlap a short distance *before* the endpoint would identify
    both tiles, contradicting the terminal face. -/
theorem Full.terminal (pack : Packing L) (lt : T ∈ L) (a : Full T p v b) :
    ¬ Through L (move p v b) v := by
  rintro ⟨U,lu,c,_⟩
  have eq : T = U := by
    obtain ⟨l,r,s,h,hl,hr,ht,left,right,above⟩ := c
    have small : Soon fun t => t < b := ⟨b,a.pos,fun _ _ h => h⟩
    have tiny : Soon fun t => t < -l := ⟨-l,by grind,fun _ _ h => h⟩
    obtain ⟨t,pt,bt,tl⟩ := (small.both tiny).sample
    have u := interior_segment (show l < -t by grind) (by grind : -t < r)
      ht left right above
    rw [show -t = (b-t)-b by grind,slide] at u
    obtain ⟨s',h',ht',inside⟩ := a.above
    have zero : move p v 0 = p := by simp only [move]; cases p; grind
    have w := interior_segment (show 0 < b-t by grind) (by grind : b-t < b)
      ht' (by rw [zero];exact a.left) a.right inside
    obtain ⟨_,_,i,j⟩ := (w.enters.both u.enters).sample
    exact pack T lt U lu _ i j
  subst U
  obtain ⟨f,hf,z,neg⟩ := a.last
  have := c.face f hf
  grind

end Seam
