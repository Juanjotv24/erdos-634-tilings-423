import LeftSupply

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

variable {e : Edge} {xs : List Edge}

theorem walk_at (l r : List Edge)
    (walk : Walk L (wall R) fixed i (l ++ e::r)) :
    Piece L (wall R) fixed (i+span fixed l) e := by
  induction l generalizing i with
  | nil => simpa [span] using walk.1
  | cons edge l ih =>
    rw [List.cons_append,Walk] at walk
    have := ih walk.2
    simpa [span,Nat.add_assoc] using this

theorem wall_distance (i : Nat) : 15*dist (wall R) i = (i:R) := by
  change 15*((i:R)*(bankFrame R).db) = (i:R)
  have := unit15 R;grind

theorem wall_half {x : R} (sh : Shape fixed T)
    (a : Full T (x,0) horizontal t) (cl : Closed T q) : 0 ≤ q.2 := by
  obtain ⟨f,lf,z,flat⟩ := a.line
  have rise := Rim.rise (sh.regular_one (.inl rfl)) (by simp : T ∈ [T]) (full_rim a) f lf z flat
  have b := cl f lf
  simp only [slope,horizontal,up,val] at z flat rise b
  have zero : f.x=0 := by grind
  rw [zero] at b z
  apply Classical.byContradiction
  intro neg
  have := OrderedRing.mul_pos (show 0 < f.y by grind) (show 0 < -q.2 by grind)
  grind

theorem closed_interval {x y : R} (a : Full T (x,0) horizontal t)
    (lo : x < y) (hi : y < x+t) : Closed T (y,0) := by
  intro f lf
  have l := a.left f lf
  have r := a.right f lf
  simp only [move,horizontal,val] at l r ⊢
  by_cases pos : 0 < f.x
  · have := OrderedRing.mul_pos pos (show 0 < y-x by grind);grind
  have := OrderedRing.mul_nonneg (show 0 ≤ -f.x by grind) (show 0 ≤ x+t-y by grind)
  grind

theorem left_of_walk (a : Tiled L U K)
    (walk : Walk (sideList L) (wall R) fixed 0 xs) : OnLeft L xs := by
  rintro l e r rfl
  obtain ⟨V,lv,full⟩ := walk_at l r walk
  rw [Nat.zero_add,wall_point] at full
  change Full V (_,0) horizontal _ at full
  have sh := side_shapes a.shape V lv
  obtain ⟨T,lt,rfl⟩ := List.mem_map.mp lv
  refine ⟨T,lt,?_,?_⟩
  · intro q cl
    have b := wall_half sh full ((side_region T (across q)).1.mpr (by rw [undo_across];exact cl))
    simp only [across] at b;grind
  intro y lo hi
  rw [Semiring.natCast_add] at hi
  have m := wall_distance (R:=R) (span fixed l)
  have n := wall_distance (R:=R) (length fixed e)
  have cl := closed_interval (y:=y) full (by grind) (by grind)
  have c := (side_region T (y,0)).1.mp cl
  rw [show undo (y,(0:R)) = (0,y) by simp only [undo,Prod.mk.injEq];grind] at c
  exact c

/-- Only the first tile at the joint needs to be examined. -/
def NoFifteen (L : List (Tile R)) := ¬ Piece (sideList L) (wall R) fixed 0 .b

theorem left_bank (a : Tiled L U K) (pos : 0 < U)
    (first : NoFifteen L) : LeftBank L n := by
  intro w _ grid lo _
  have sup := wall_supply a pos grid (wall_bound a grid lo)
  obtain ⟨word,walk,ge,_⟩ := reach (side_pack a.pack) sup 0 (wall_cut a)
  change w*15 ≤ 0+span fixed word at ge
  cases word with
  | nil => simp [span] at ge;omega
  | cons x xs =>
    refine ⟨x,xs,?_,by omega,left_of_walk a walk⟩
    intro eq;subst x;exact first walk.1

end Forced
