import JointEnds

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

theorem no_vertical_corner (a : Tiled L 0 K) (sup : Support (fan L) (O R) (ray 0)) : False := by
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
  obtain ⟨t,_,le,bk,opt⟩ := pr 0 (by grind) sup
  have small : 31*t=15 := by unfold MoveTo at opt;grind
  exact ray_31 pr (.inr (.inl eq)) le bk small


theorem vertical_support (a : Tiled L U K) (lt : T ∈ L)
    (side : AtSide tileSize T (O R) horizontal t w f g h)
    (zero : w.1=0) : Support (fan L) (O R) (ray 0) := by
  have high := side.higher
  have gy := side.marked.first.2.1
  have gz := side.marked.third.2.2
  have inc := side.inc
  simp only [O,val,slope,horizontal] at high gy gz inc
  have pos : 0 < w.2 := by grind
  have eq : g.y=0 := zero_right pos (by grind)
  obtain ⟨p,hp⟩ := (a.shape T lt).solid
  have mem := (side.marked.faces g).mpr (by simp)
  have inside := hp g mem
  have px : 0 < p.1 := positive_factor (show 0 < g.x by grind) (by
    simp only [val,eq] at inside;grind)
  have lm : wheel (sideTile T) ∈ fan L :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨T,lt,rfl⟩,rfl⟩
  refine ⟨_,lm,w.2,p.2,p.1,pos,px,?_,?_,?_,pivot (sideFace g),
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨g,mem,rfl⟩,rfl⟩,?_,?_⟩
  · apply (spin_region _ _).1.mpr;apply (side_region _ _).1.mpr
    rw [back_fan,show (-(O R).2,(O R).1)=O R by simp only [O,Prod.mk.injEq];grind]
    exact side.full.left
  · apply (spin_region _ _).1.mpr;apply (side_region _ _).1.mpr
    rw [back_fan,show (-(move (O R) (ray 0) w.2).2,(move (O R) (ray 0) w.2).1)=w by
      cases w;simp only [O,move,ray,Prod.mk.injEq] at *;grind]
    exact side.marked.cycle.cycle.closed_second
  · apply (spin_region _ _).2.mpr;apply (side_region _ _).2.mpr
    rw [back_fan]
    let r := move (move (O R) (ray 0) p.2) down p.1
    rw [show (-r.2,r.1)=p by cases p;simp only [r,move,O,ray,down,Prod.mk.injEq];grind]
    exact hp
  · simp only [pivot,sideFace,O,val];grind
  simp only [pivot,sideFace,ray,slope];grind

theorem short_alpha_not_corner (a : Tiled L 0 K) (lt : T ∈ L)
    (side : AtSide tileSize T (O R) horizontal t w f g h)
    (len : 16*t=15) (opp : distance2 tileSize (move (O R) horizontal t) w=16) : False := by
  obtain ⟨det,prod,sz⟩ := h_data side
  have sqt : 256*sq t = 225 := by
    have := congrArg (fun x => x*x) len
    unfold sq;grind
  unfold Pair at sz
  have u : distance2 tileSize (O R) w=256 := by grind
  have vert : w.1 = 0 := by
    apply zero_right side.full.pos
    simp only [O] at prod det u opp;grind
  exact no_vertical_corner a (vertical_support a lt side vert)

end Forced
