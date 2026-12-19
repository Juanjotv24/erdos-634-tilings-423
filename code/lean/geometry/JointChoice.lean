import JointCuts

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

variable {z b u : R}
variable {M : List (Tile R)} {V J : R}

theorem exposed (pack : Packing L) (lt : T ∈ L) (solid : ∃ q, Inside T q)
    (m : Marked T f g h w q (O R)) {D : Tile R} (ld : D ∈ L) :
    ¬ Soon fun t => Inside D (blend (O R) w t) := by
  intro inn
  have sm : Soon fun t : R => t < 1 := ⟨1,OrderedRing.zero_lt_one,fun _ _ h => h⟩
  obtain ⟨s,hs,i,small⟩ := (inn.both sm).sample
  have closed := closed_blend m.cycle.closed_second m.cycle.cycle.closed_second hs small
  let p := blend (O R) w s
  obtain ⟨u,ok⟩ := solid
  have near : Soon fun t => Inside D (blend p u t) := by
    apply eventually_all D (fun l t => 0 < val l (blend p u t))
    intro l hl
    apply (affine_pos (val l u - val l p) (i l hl)).mono
    intro t pos;rw [blend_val];grind
  obtain ⟨t,ht,ii,small'⟩ := (near.both sm).sample
  have eq : T = D := by
    refine pack T lt D ld _ ?_ ii
    intro l hl
    rw [blend_val]
    have := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (closed l hl)
    have := OrderedRing.mul_pos ht (ok l hl)
    unfold p;grind
  subst D
  have b := i g ((m.faces g).mpr (by simp))
  rw [blend_val,m.third.2.2,m.first.2.1] at b
  grind

def Barrier (L : List (Tile R)) (u : R) :=
  ∀ T ∈ L, ¬ Soon fun t => Inside T (-u*t,t)

theorem Barrier.fence (d : Barrier L u) : Fence L u := by
  intro W lw inn
  obtain ⟨_,lv,rfl⟩ := List.mem_map.mp lw
  obtain ⟨T,lt,rfl⟩ := List.mem_map.mp lv
  apply d T lt
  apply inn.mono
  intro t i
  have ok := (side_region T _).2.mp ((spin_region _ _).2.mp i)
  rw [back_fan] at ok
  rw [show (-(move (O R) (ray u) t).2,(move (O R) (ray u) t).1) = (-u*t,t) by
    simp only [move,O,ray,Prod.mk.injEq];grind] at ok
  exact ok

theorem shrink {d : R} {P : R → Prop} (pos : 0 < d) (soon : Soon P) :
    Soon fun t => P (t*d) := by
  obtain ⟨e,he,bound⟩ := soon
  obtain ⟨l,hl,tiny⟩ := affine_pos (-d) he
  refine ⟨l,hl,fun t ht small => bound _ (OrderedRing.mul_pos ht pos) ?_⟩
  have := tiny t ht small;grind

def GammaStart (L : List (Tile R)) :=
  ∃ T ∈ L, ∃ t w f g h, AtSide tileSize T (O R) horizontal t w f g h ∧
    distance2 tileSize (move (O R) horizontal t) w = 256

theorem gamma_barrier (a : Tiled L U K) (start : GammaStart L) :
    ∃ z : R, 16*z=15 ∧ Barrier L z := by
  obtain ⟨T,lt,t,w,f,g,h,m,opp⟩ := start
  obtain ⟨_,x,y⟩ := obtuse m opp
  have high := m.higher
  simp only [O] at x y high
  refine ⟨-(t*w.1),by grind,fun D ld inn => exposed a.pack lt (a.shape T lt).solid m.marked ld ?_⟩
  apply (shrink (show 0 < w.2 by grind) inn).mono
  intro s i
  rw [show blend (O R) w s = (- -(t*w.1)*(s*w.2),s*w.2) by
    simp only [blend,O,Prod.mk.injEq];grind]
  exact i

theorem fifteen_barrier (a : Tiled L U K) (bad : ¬ NoFifteen L) :
    ∃ z : R, (31*z=15 ∨ z=1) ∧ Barrier L z := by
  obtain ⟨T,f,g,h,w,d⟩ := first_blade a (Classical.byContradiction bad)
  obtain ⟨c,opts,rot⟩ := d.turn
  have high := d.above
  have x : 0 < w.1 := by
    have := d.nonneg
    rcases opts with rfl|e|rfl <;> grind
  let z := w.2*w.1⁻¹
  have eq : w.2=z*w.1 := by
    have := Field.mul_inv_cancel (a:=w.1) (by grind)
    unfold z;grind
  have linear : 31*z=15 ∨ z=1 := by
    have mb : (465+c)*z = 450 := by
      have := zero_right x (b:=(465+c)*z-450) (by grind)
      grind
    grind
  refine ⟨z,linear,?_⟩
  intro D ld inn
  have mem : wheel (sideTile D) ∈ fan L :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨D,ld,rfl⟩,rfl⟩
  apply exposed (fan_pack a.pack) d.mem (fan_solid a d.mem) d.mark mem
  apply (shrink x inn).mono
  intro s i
  apply (spin_region _ _).2.mpr
  apply (side_region _ _).2.mpr
  rw [back_fan,show (-(blend (O R) w s).2,(blend (O R) w s).1) =
    (-z*(s*w.1),s*w.1) by simp only [blend,O,Prod.mk.injEq];grind]
  exact i

/-- Only one inclusion of interiors is needed for the mirror charts. -/
def Mirrors (L M : List (Tile R)) :=
  ∃ c : R, 256*c=465 ∧ ∀ T ∈ L, ∃ D ∈ M, ∀ x y, Inside T (x,y) → Inside D (-x-c*y,y)

theorem against (a : Tiled L U K) (pu : 0 < U) (pk : 0 < K)
    (mir : Mirrors L M) (bar : Barrier M z)
    (slope : 16*z=15 ∨ 31*z=15 ∨ z=1) : NoFifteen L := by
  obtain ⟨c,eq,r⟩ := mir
  have cut : Barrier L (c-z) := by
    intro T lt inn
    obtain ⟨D,ld,m⟩ := r T lt
    apply bar D ld
    apply inn.mono
    intro t i
    have b := m _ _ i
    rw [show - (-(c-z)*t)-c*t= -z*t by grind] at b
    exact b
  exact fence_forces a pu pk cut.fence (by unfold Forbidden;grind)

theorem stopped_choice (a : Tiled L U K) (b : Tiled M V J) (pu : 0 < U) (pk : 0 < K)
    (mir : Mirrors L M) (gamma : GammaStart M) : NoFifteen L := by
  obtain ⟨_,s,bar⟩ := gamma_barrier b gamma
  exact against a pu pk mir bar (.inl s)

theorem joint_choice (a : Tiled L U K) (b : Tiled M V J) (pu : 0 < U) (pk : 0 < K)
    (mir : Mirrors L M) : NoFifteen L ∨ NoFifteen M := by
  by_cases ok : NoFifteen M
  · exact .inr ok
  obtain ⟨_,s,bar⟩ := fifteen_barrier b ok
  exact .inl (against a pu pk mir bar (.inr s))

end Forced
