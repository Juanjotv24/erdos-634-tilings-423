import LeftChart

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

theorem wall_point (i : Nat) : point (wall R) i = (dist (wall R) i,0) := by
  simp only [point,wall,level,horizontal,move,Prod.mk.injEq,Semiring.natCast_zero];grind

theorem wall_support {y : R} (lt : direct 0 y ∈ L) (lo : 0 ≤ t) (hi : t < 1) :
    Support (sideList L) (y+t,0) horizontal := by
  obtain ⟨s,hs,small⟩ := smaller (show 0 < 1-t by grind)
  let d := s*(bankFrame R).db
  have u := unit15 R
  have ed : 15*d = s := by unfold d;grind
  have c := shear_eq R
  have cd : 15*(shear R*d) = 31*d := by grind
  refine ⟨_,List.mem_map.mpr ⟨direct 0 y,lt,rfl⟩,1-t,s,d,by grind,by grind,
    (side_region _ _).1.mpr ?_,(side_region _ _).1.mpr ?_,(side_region _ _).2.mpr ?_,
    sideFace ⟨1,0,0⟩,List.mem_map.mpr ⟨⟨1,0,0⟩,?_,rfl⟩,?_,?_⟩
  all_goals simp only [Closed,Inside,direct,List.forall_mem_cons,val,slope,
    move,horizontal,down,undo,sideFace] <;> first | grind | simp

theorem wall_supply (a : Tiled L U K) (pos : 0 < U) (grid : GridH L n)
    (bound : (n:R) ≤ K) : Supply (sideList L) (wall R) fixed (n*fixed.b) := by
  have sh := side_shapes a.shape
  have both (i : Nat) (lt : i < n*fixed.b) :
      Covered (sideList L) (point (wall R) i) horizontal ∧
      Backed (sideList L) (point (wall R) i) horizontal := by
    obtain ⟨q,hq,t,lo,hi,eq⟩ := cell (wall R) (bankFrame R).stepB lt
    rw [wall_point,eq]
    have nonneg := OrderedRing.natCast_nonneg (R:=R) (a:=q)
    have h : ((q+1:Nat):R) ≤ (n:R) := by
      rcases Nat.eq_or_lt_of_le (show q+1 ≤ n by omega) with e|l
      · rw [e];exact Std.le_refl _
      exact Std.le_of_lt (cast_less l)
    rw [Semiring.natCast_succ] at h
    have d := grid.1 0 q hq (by omega)
    rw [Semiring.natCast_zero] at d
    exact ⟨side_cover a pos (by grind) (by grind),backed_of_support (wall_support d lo hi)⟩
  refine ⟨?_,fun i hi => (both i hi).1,fun i hi => (both i hi).2,
    fun i _ => level_metric sh (bankFrame R) 0 i⟩
  intro T lt f hf flat
  exact (sh T lt).regular_one (.inl rfl) T (by simp) f hf flat

theorem wall_cut (a : Tiled L U K) : Cut (sideList L) (wall R) 0 := by
  rintro ⟨_,lt,⟨s,_,_,_,neg,_,_,left,_⟩,_⟩
  obtain ⟨T,ht,rfl⟩ := List.mem_map.mp lt
  have low := (a.inside _ ht _ ((side_region T _).1.mp left)).1
  simp only [point,wall,level,move,horizontal,undo,dist,Semiring.natCast_zero] at low
  grind

theorem wall_bound (a : Tiled L U K) (grid : GridH L n) (lo : 1 ≤ n) : (n:R) ≤ K := by
  have lt := grid.1 (n-1) 0 (by omega) (by omega)
  have eq : ((n-1:Nat):R)+1 = (n:R) := by
    rw [← Semiring.natCast_succ,show n-1+1=n by omega]
  rw [Semiring.natCast_zero] at lt
  have inside := (a.inside _ lt ((n:R),0) (by
    simp only [Closed,direct,List.forall_mem_cons,val];grind)).2.1
  grind

end Forced
