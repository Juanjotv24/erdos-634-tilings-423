import FourCuts
import LocatedBlock

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}

theorem grid_seeds (patch : GridH L 4) (u : Nat) :
    ∀ a ∈ gridRequired u, Seen L u a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|mem
  · exact Or.inl rfl
  obtain ⟨j,hj,e⟩ := List.mem_flatMap.mp mem
  have small := List.mem_range.mp hj
  rcases List.mem_append.mp e with lower|upper
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp lower
    have := List.mem_range.mp hi
    refine Or.inr ⟨_,patch.1 i j small (by omega),_,_,_,_,_,_,direct_marks _ _,?_,?_,?_,?_⟩
    · unfold Positive; grind
    all_goals
      simp only [directAt,Reads,grid,D,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast]
      grind
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp upper
  have := List.mem_range.mp hi
  refine Or.inr ⟨_,patch.2 i j small (by omega),_,_,_,_,_,_,inverse_marks _ _,?_,?_,?_,?_⟩
  · unfold Positive; grind
  all_goals
    simp only [inverseAt,Reads,grid,D,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast]
    grind

theorem grid_opposite (a : Tiled L (u:R) K) (pu : 0 < (u:R))
    (no : NoFifteen L) (patch : GridH L 4) :
    ∃ b ∈ bank u, Seen L u b := by
  have one : GridH L 1 :=
    ⟨fun i j r h => patch.1 i j (by omega) (by omega),fun i j r h => patch.2 i j (by omega) (by omega)⟩
  have sup := wall_supply a pu one (wall_bound a one (by decide))
  obtain ⟨word,walk,ge,_⟩ := reach (side_pack a.pack) sup 0 (wall_cut a)
  cases word with
  | nil => simp [span,fixed] at ge
  | cons e xs =>
    have ne : e ≠ Edge.b := by rintro rfl;exact no walk.1
    obtain ⟨V,lv,full⟩ := walk.1
    have zero : point (wall R) 0 = O R := by
      simp only [wall_point,dist,Semiring.natCast_zero,O,Prod.mk.injEq];grind
    have cut := wall_cut a
    unfold Cut at cut
    rw [zero] at cut full
    have shape := side_shapes a.shape V lv
    have reg : Regular (sideList L) horizontal :=
      fun U lu => (side_shapes a.shape U lu).regular_one (.inl rfl) U (by simp)
    have start := Rim.endpoint reg lv (full_rim full) cut
    obtain ⟨t,w,f,g,h,m⟩ := at_start shape (.inl rfl) start
    have eq := same_end m.full full
    subst t
    obtain ⟨U,lu,rfl⟩ := List.mem_map.mp lv
    apply read_left m lu _ u
    rw [wall_distance]
    cases e <;> simp only [length,fixed] <;> grind


theorem grid_model (til : Tiled L (u:R) K) (pu : 0 < (u:R))
    (no : NoFifteen L) (patch : GridH L 4) : gridModel u (Seen L u) := by
  refine ⟨fun _ _ => orient,grid_seeds patch u,grid_opposite til pu no patch,?_,
    separated til,responds til⟩
  intro a yes ne
  exact List.all_eq_true.mpr (fun x mem =>
    four_legal_point (in_target til yes ne x mem)
      (four_read_edges til (four_boundary_cuts til patch) yes ne x mem))

theorem exclude_grid (ex : gridExcluded u) (til : Tiled L (u:R) K) (pos : 0 < u)
    (no : NoFifteen L) : ¬ GridH L 4 := by
  have pu : 0 < (u:R) := by simpa only [Semiring.natCast_zero] using cast_less (R:=R) pos
  exact fun grid => ex _ (grid_model til pu no grid)

end Trace423
