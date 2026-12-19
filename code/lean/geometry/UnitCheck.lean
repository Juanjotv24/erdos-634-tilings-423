import GridShapes

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}

/-- A positive test of the geometry, supplying even the angular
    and boundary inputs in the one-tile case. -/
def singleton (R : Type) [Field R] : List (Tile R) := [direct 0 0]

theorem unit_closed (p : Point R) :
    Closed (direct 0 0) p ↔ Delta (NatCast.natCast (1:Nat) : R) p := by
  simp only [Closed,direct,List.forall_mem_cons,val,Delta,Semiring.natCast_succ,
    Semiring.natCast_zero]
  grind

theorem unit_dissection (d : Lengths) : Dissection d (singleton R) 1 where
  shape := by
    intro T ht
    simp only [singleton,List.mem_singleton] at ht
    subst T
    exact direct_shape d _ _
  inside := by
    intro T ht p hp
    simp only [singleton,List.mem_singleton] at ht
    subst T
    exact (unit_closed p).mp hp
  cover := fun q h => ⟨_,by simp [singleton],(unit_closed q).mpr h⟩
  pack := by
    intro T ht U hu _ _ _
    simp only [singleton,List.mem_singleton] at ht hu
    exact ht.trans hu.symm

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem unit_angles (F : Frame R d) : Angles F (singleton R) 1 where
  gap := by
    intro r n i row pos lt
    have := row.1
    omega
  lift := by
    intro r n floor
    refine ⟨floor.1,?_,floor.2.2.2⟩
    intro x lt
    have := floor.1
    rw [show r = 0 by omega,show x = 0 by omega,Semiring.natCast_zero]
    simp [singleton]

theorem unit_side (d : Lengths) : Full (direct (0:R) 0) (0,0) horizontal 1 := by
  have pos := OrderedRing.zero_lt_one (R:=R)
  let f : Face R := ⟨0,1,0⟩
  have mem : f ∈ direct 0 0 := by
    have : -(0:R) = 0 := by grind
    simp [direct,f,this]
  have z : val f (0,0) = 0 := by simp only [val,f];grind
  have flat : slope f horizontal = 0 := by simp only [slope,f,horizontal];grind
  have rise : 0 < slope f up := by simp only [slope,f,up];grind
  refine ⟨pos,?_,?_,⟨f,mem,z,flat⟩,?_,above_line (direct_shape d _ _) (.inl rfl)
    mem z flat rise⟩
  · simp only [Closed,direct,List.forall_mem_cons,val]; grind
  · simp only [Closed,direct,List.forall_mem_cons,val,move,horizontal]; grind
  · refine ⟨⟨-1,-1,0+0+1⟩,by simp [direct],?_,?_⟩
    all_goals simp only [val,slope,move,horizontal] <;> grind

theorem unit_caps (F : Frame R d) : Caps d (diagram F (singleton R) 1) 1 where
  start := by
    have edge : Piece (singleton R) (level F 0) d 0 .b := by
      refine ⟨direct 0 0,by simp [singleton],?_⟩
      have pt : point (level F 0) 0 = (0,0) := by
        simp only [point,move,level,dist,Semiring.natCast_zero,Prod.mk.injEq]
        grind
      rw [pt,show dist (level F 0) (length d .b) = 1 from F.stepB]
      exact unit_side d
    refine ⟨[.b],⟨by decide,⟨edge,trivial⟩,by simp [span,length],.inl rfl⟩,?_⟩
    exact ⟨[(.c,false)],by simp [span,length,Admissible]⟩
  peel := by
    intro r n eq lt
    omega

theorem unit_grid (F : Frame R d) (sh : Short d) (pa : 0 < d.a) (pf : 1 ≤ d.f) :
    ∀ T, T ∈ singleton R ↔ Grid 1 T :=
  grid_without_metric sh pa (unit_dissection d) (unit_angles F) (unit_caps F) pf

end Seam
