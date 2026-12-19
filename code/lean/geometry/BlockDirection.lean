import BlockGate

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t : R} {i j r n s : Nat}

/-- Express the third point in the basis (v, up). If it lies
    strictly to the left, the vertical ray is internal. -/
theorem vertical_entry (m : Marked T f g h w q p)
    (sf : 0 < slope f up) (sg : 0 < slope g v) (vx : v.1 = 1)
    (high : 0 < w.2-p.2 - v.2*(w.1-p.1)) (left : w.1 < p.1) :
    Soon fun a => Inside T (move p up a) := by
  apply wedge_ray m sf
  apply positive_factor high
  have pos := OrderedRing.mul_pos (show 0 < p.1-w.1 by grind) sg
  have z := m.third.2.2
  have y := m.first.2.1
  simp only [slope,up,vx,val] at pos z y ⊢
  grind

theorem horizontal_bound (a : AtSide tileSize T p horizontal t w f g h)
    (pack : Packing L) (sh : Shaped tileSize L) (lt : T ∈ L)
    (gate : Gate L p horizontal) : p.1 ≤ w.1 := by
  by_cases bad : w.1 < p.1
  · have high := a.higher
    exact False.elim (gate.blocks pack sh lt a.full.pos a.full.right
      (vertical_entry a.marked a.rise a.inc rfl
        (by simp only [horizontal];grind) bad))
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem return_one (p : Point R) :
    move (move p diagonal 1) back 1 = p := by
  cases p
  simp only [move,diagonal,back,Prod.mk.injEq];grind

theorem diagonal_bound (a : AtSide tileSize T p diagonal 1 w f g h)
    (pack : Packing L) (sh : Shaped tileSize L) (lt : T ∈ L)
    (gate : Gate L (move p diagonal 1) back) :
    (move p diagonal 1).1 ≤ w.1 := by
  by_cases bad : w.1 < (move p diagonal 1).1
  · have sg : 0 < slope h back := by
      have neg := a.neg
      simp only [slope,diagonal,back] at neg ⊢;grind
    have high := diagonal_height a
    have enter := vertical_entry a.marked.flip a.rise sg rfl
      (by simp only [move,diagonal,back];grind) bad
    exact False.elim (gate.blocks pack sh lt OrderedRing.zero_lt_one
      (by rw [return_one];exact a.full.left) enter)
  grind

theorem cut_side {v : Point R} (ax : Axis v) (sh : Shaped tileSize L)
    (lt : T ∈ L) (full : Full T p v t) (cut : ¬ Through L p v) :
    ∃ w f g h, AtSide tileSize T p v t w f g h := by
  have reg : Regular L v := by
    intro U lu
    exact (sh U lu).regular_one ax U (by simp)
  have st := Rim.endpoint reg lt (full_rim full) cut
  obtain ⟨s,w,f,g,h,a⟩ := at_start (sh T lt) ax st
  have e := same_end a.full full
  subst s
  exact ⟨w,f,g,h,a⟩

end Forced
