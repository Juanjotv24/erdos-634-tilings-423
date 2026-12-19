import JointChoice

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

variable {z b u : R}
variable {M : List (Tile R)} {V J : R}

theorem first_direct (a : Tiled L U K) (start : AlphaStart L) : direct (0:R) 0 ∈ L := by
  obtain ⟨T,lt,w,f,g,c,u,alpha⟩ := start
  have m := u.marked
  rw [alpha_coordinates u rfl alpha,
    show move ((0,0) : Point R) horizontal 1 = (0+1,0) by
      simp only [move,horizontal,Prod.mk.injEq];grind] at m
  rw [← a.norm.lower lt m]
  exact lt

theorem initial_support (lt : direct (0:R) 0 ∈ L) :
    Support (fan L) (O R) (ray 0) := by
  let T := direct (0:R) 0
  let d := (bankFrame R).db
  have pos := OrderedRing.zero_lt_one (R:=R)
  have e : 15*d=1 := unit15 R
  have mem : wheel (sideTile T) ∈ fan L :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,lt,rfl⟩,rfl⟩
  refine ⟨_,mem,1,d,d,pos,by grind,?_,?_,?_,pivot (sideFace ⟨1,0,0⟩),
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨⟨1,0,0⟩,by simp [T,direct];grind,rfl⟩,rfl⟩,?_,?_⟩
  · apply (spin_region _ _).1.mpr;apply (side_region _ _).1.mpr;rw [back_fan];simp only [T,direct,Closed,List.forall_mem_cons,O,val];grind
  · apply (spin_region _ _).1.mpr;apply (side_region _ _).1.mpr;rw [back_fan];simp only [T,direct,Closed,List.forall_mem_cons,O,val,move,ray];grind
  · apply (spin_region _ _).2.mpr;apply (side_region _ _).2.mpr;rw [back_fan];simp only [T,direct,Inside,List.forall_mem_cons,val,move,ray,down,O];grind
  all_goals simp only [val,slope,ray,O,pivot,sideFace] <;> grind

theorem leg_fence (a : Tiled L 0 K) (eq : 256*u=209) : Fence L u := by
  apply Barrier.fence
  intro T lt inn
  obtain ⟨s,hs,i⟩ := inn.sample
  obtain ⟨t,ht,inside⟩ := (i.tiny ((-1,0) : Point R)).sample
  have b := (a.inside _ lt _ (fun l hl => Std.le_of_lt (inside l hl))).2.2
  have m : 256*(u*s)=209*s := by grind
  simp only [move] at b;grind

theorem alpha_not_corner (a : Tiled L 0 K) (start : AlphaStart L) : False := by
  have pk : 0 < K := by have := a.base;grind
  let u := 209*(256:R)⁻¹
  have eq : 256*u=209 := by
    have := Field.mul_inv_cancel (a:=(256:R)) (by grind)
    unfold u;grind
  have cut := leg_fence a eq
  have pr : Progress L u := by
    intro z lt sup
    obtain ⟨_,_,_,_,_,_,d⟩ := blade_start a (.inr ⟨rfl,by grind⟩) pk sup
    obtain ⟨t,gt,le,bk,opt,_⟩ := d.follow a cut lt
    exact ⟨t,gt,le,bk,opt⟩
  obtain ⟨t,_,le,bk,opt⟩ := pr 0 (by grind) (initial_support (first_direct a start))
  have small : 31*t=15 := by unfold MoveTo at opt;grind
  exact ray_31 pr (.inr (.inl eq)) le bk small

theorem gamma_not_corner (a : Tiled L 0 K) (start : GammaStart L) : False := by
  obtain ⟨T,lt,t,w,f,g,h,m,opp⟩ := start
  obtain ⟨_,x,y⟩ := obtuse m opp
  have ok := (a.inside _ lt _ m.marked.cycle.cycle.closed_second).2.2
  have e := OrderedRing.mul_nonneg (Std.le_of_lt m.full.pos) ok
  simp only [O] at x y;grind

theorem gamma_interior (start : GammaStart L) (eq : 256*u=225) :
    ¬ Barrier L u := by
  obtain ⟨T,lt,t,w,f,g,h,m,opp⟩ := start
  obtain ⟨_,x,y⟩ := obtuse m opp
  intro bar
  apply bar T lt
  have ray : Soon fun t => Inside T (move (O R) (-u,1) t) := by
    apply wedge_ray m.marked
    · have flat := m.flat
      have rise := m.rise
      simp only [slope,horizontal,up] at flat rise ⊢
      have fx : f.x=0 := by grind
      rw [fx];grind
    have inc := m.inc
    have gw := m.marked.first.2.1
    have gz := m.marked.third.2.2
    simp only [val,slope,horizontal,O] at inc gw gz x y ⊢
    have b : 16*g.y = 15*g.x := by
      have ew : 16*(t*(g.x*w.1+g.y*w.2))=0 := by grind
      grind
    have d : 256*(g.x*u)=225*g.x := by grind
    grind
  apply ray.mono
  intro s i
  rw [show (-u*s,s)=move (O R) (-u,1) s by simp only [O,move,Prod.mk.injEq];grind]
  exact i

theorem no_double_gamma (b : Tiled M V J) (mir : Mirrors L M)
    (left : GammaStart M) (right : GammaStart L) : False := by
  obtain ⟨z,sz,bar⟩ := gamma_barrier b left
  obtain ⟨c,eq,r⟩ := mir
  apply gamma_interior right (u:=c-z) (by grind)
  intro T lt inn
  obtain ⟨D,ld,m⟩ := r T lt
  apply bar D ld
  apply inn.mono
  intro t i
  have e := m _ _ i
  rw [show - (-(c-z)*t)-c*t= -z*t by grind] at e
  exact e

end Forced
