import GeometricGrid

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}
variable {r n : Nat} {D : Track R}

/-- At the external bottom, a putative open segment in a tile's
    interior would have interior points outside the target. -/
theorem base_rim (tiles : Dissection d L k) (p : Point R) (bottom : p.2 = 0)
    (room : Room (k:R) p horizontal) :
    ∃ T ∈ L, Rim T p horizontal := by
  obtain ⟨U,lu,h⟩ := recurrent (tiles.tiling.covered room)
  refine ⟨U,lu,?_,h.front,?_⟩
  · rcases h.alternative with ok|line
    · exact ok
    obtain ⟨s,_,inside⟩ := line.sample
    obtain ⟨t,ht,inside'⟩ := (inside.tiny down).sample
    have := (tiles.inside U lu _ (fun l hl => Std.le_of_lt (inside' l hl))).2.1
    simp only [move,down,horizontal,bottom] at this
    grind
  · obtain ⟨s,_,_,near⟩ := h 1 OrderedRing.zero_lt_one
    obtain ⟨t,ht,_,yes⟩ := near 1 OrderedRing.zero_lt_one
    exact ⟨s,t,ht,yes⟩

theorem floor_rim (tiles : Dissection d L k) (sum : r+n = k)
    (support : supported L r n) {i : Nat} (lt : i < n*d.b) :
    ∃ T ∈ L, Rim T (point (level F r) i) horizontal := by
  obtain ⟨q,hq,t,lo,hi,eq⟩ := cell (level F r) F.stepB lt
  have pt : point (level F r) i = ((q:R)+t,(r:R)) := by
    rw [point,eq]
    simp only [move,level,horizontal,Prod.mk.injEq]
    grind
  rw [pt]
  have room : Room (k:R) ((q:R)+t,(r:R)) horizontal := by
    have tot : ((q+1+r:Nat):R) ≤ (k:R) := by
      by_cases e : q+1+r = k
      · rw [e];exact Std.le_refl _
      exact Std.le_of_lt (cast_less (by omega))
    rw [Semiring.natCast_add (q+1),Semiring.natCast_succ] at tot
    have := OrderedRing.natCast_nonneg (R:=R) (a:=q)
    exact ⟨by grind,OrderedRing.natCast_nonneg,by grind,.inl rfl⟩
  rcases support with z|below
  · subst r
    exact base_rim tiles _ Semiring.natCast_zero room
  by_cases z : r = 0
  · subst r; exact base_rim tiles _ Semiring.natCast_zero room
  have s := inverse_support (below q hq) lo hi
  rw [← Semiring.natCast_succ, show r-1+1 = r by omega] at s
  exact rim_of_cover tiles.pack (tiles.tiling.covered room) (backed_of_support s)

theorem right_stop (tiles : Dissection d L k) (sum : r+n = k) :
    Cut L (level F r) (n*d.b) := by
  rintro ⟨U,lu,⟨_,s,_,_,_,hs,_,_,closed,_⟩,_⟩
  have h := (tiles.inside U lu _ closed).2.2
  rw [level_point,← sum,Semiring.natCast_add] at h
  simp only [move,level,horizontal] at h
  grind

/-- An endpoint-to-endpoint word along either the base or an exposed strip. -/
theorem boundary_tail (tiles : Dissection d L k) (sum : r+n = k)
    (support : supported L r n) (i : Nat) (le : i ≤ n*d.b)
    (cut : Cut L (level F r) i) :
    ∃ w, Walk L (level F r) d i w ∧ i + span d w = n*d.b := by
  by_cases lt : i < n*d.b
  · obtain ⟨U,lu,rim⟩ := floor_rim (F:=F) tiles sum support lt
    have start := Rim.endpoint (tiles.tiling.regular (.inl rfl)) lu rim cut
    obtain ⟨e,side⟩ := level_metric tiles.shape F r i U lu start
    have part : Piece L (level F r) d i e := ⟨U,lu,side⟩
    have pos := part.positive
    have next := part.limit_at le (by omega) (right_stop tiles sum)
    obtain ⟨w,ok,len⟩ := boundary_tail tiles sum support _ next (Piece.stop tiles.pack part)
    refine ⟨e::w,⟨part,ok⟩,?_⟩
    simp only [span,List.map_cons,List.sum_cons] at *
    omega
  · exact ⟨[],trivial,by simp [span];omega⟩
termination_by n*d.b-i

theorem boundary_word (F : Frame R d) (tiles : Dissection d L k) (sum : r+n = k)
    (support : supported L r n) :
    ∃ w, Walk L (level F r) d 0 w ∧ span d w = n*d.b := by
  obtain ⟨w,ok,len⟩ := boundary_tail tiles sum support 0 (Nat.zero_le _)
    (left_stop tiles.tiling.fits rfl (origin F r))
  exact ⟨w,ok,by omega⟩

end Seam
