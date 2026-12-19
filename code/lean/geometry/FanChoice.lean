import FanAlgebra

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
variable {z s : R}

def StartsB (L : List (Tile R)) := ∃ T ∈ L, Full T (O R) horizontal 1

theorem FanTile.alpha (a : FanTile d L z s T f g h w) (geo : Geometry R d)
    (sh : Short d) (tiles : Dissection d L k) (bound : k ≤ d.f)
    (G : Frame R (turn d))
    (ang : dbl d (s,z*s) w = B R d+C R d-A R d)
    (lens : distance2 d (O R) (s,z*s) = B R d ∨ distance2 d (O R) w = B R d) :
    StartsB L := by
  have eq := (projection_formulas d (s,z*s) w).1
  rw [ang,a.area geo] at eq
  have norm : 0 < distance2 d (O R) (s,z*s) := by
    have sz := a.sizes
    have := geo.obtuse;have := geo.pa;have := geo.pb
    simp only [Sizes] at sz;grind
  have cp : 0 < C R d := by have := geo.obtuse;have := geo.pa;have := geo.pb;grind
  have n1 := OrderedRing.mul_nonneg (Std.le_of_lt norm) a.nonneg
  have n2 := OrderedRing.mul_nonneg (Std.le_of_lt cp)
    (OrderedRing.mul_nonneg a.le (Std.le_of_lt a.pos))
  simp only at eq
  have wx := zero_right norm (b:=w.1) (by grind)
  have zy := zero_right cp (b:=z*s) (by grind)
  have y : 0 < w.2 := by have high := a.above;rw [wx] at high;grind
  have m := a.mark
  rw [zy,show w = (0,w.2) by cases w; simp only [Prod.mk.injEq] at *;grind] at m
  rcases lens with first|second
  · rw [zy] at first
    have id : sq ((d.b:R)*s) = sq ((d.b:R)*1) := by
      simp only [distance2,B,O,sq] at first ⊢;grind
    have bp : 0 < (d.b:R) := cast_pos (by
      by_cases bz : d.b = 0
      · have := geo.pb
        simp only [B,bz,Semiring.natCast_zero,sq] at this;grind
      omega)
    have one := OrderedRing.zero_lt_one (R:=R)
    have e := sq_unique (OrderedRing.mul_pos bp a.pos)
      (Std.le_of_lt (OrderedRing.mul_pos bp one)) id
    have e1 := zero_right bp (b:=s-1) (by grind)
    have side := axis_full (tiles.shape _ a.mem) a.pos y m
    rw [show s = 1 by grind] at side
    exact ⟨_,a.mem,side⟩
  · have id : sq (((turn d).b:R)*w.2) = sq (d.b:R) := by
      simp only [turn,distance2,O,B,wx,sq] at second ⊢;grind
    have e := recover_parameter y G.stepB id
    have side := axis_full (tiles.shape _ a.mem).transposed y a.pos m.cycle.flip.transposed
    rw [e] at side
    exact False.elim (forbid_vertical_b sh geo tiles G bound a.mem side)

def BetaStep (d : Lengths) (z : R) (w : Point R) :=
  let v := B R d+C R d*z
  0 ≤ A R d-v ∧ (A R d-v)*w.2 = v*w.1 ∧ 0 < w.2

theorem FanTile.beta (a : FanTile d L z s T f g h w) (geo : Geometry R d)
    (ang : dbl d (s,z*s) w = A R d+C R d-B R d) :
    BetaStep d z w := by
  have eq := projection_formulas d (s,z*s) w
  simp only [ang,a.area geo] at eq
  let v := B R d+C R d*z
  let N := distance2 d (O R) (s,z*s)
  have first : N*w.1 = s*(A R d-v) := by unfold N v;grind
  have second : N*w.2 = s*v := by unfold N v;grind
  have norm : 0 < N := by
    have sz := a.sizes
    have := geo.obtuse;have := geo.pa;have := geo.pb
    simp only [Sizes] at sz; unfold N; grind
  have nonneg := OrderedRing.mul_nonneg (Std.le_of_lt norm) a.nonneg
  have wy : 0 < w.2 := by
    have := OrderedRing.mul_nonneg a.le a.nonneg
    have := a.above;grind
  change 0 ≤ A R d-v ∧ (A R d-v)*w.2 = v*w.1 ∧ _
  refine ⟨?_,?_,wy⟩
  · by_cases bad : A R d-v < 0
    · have := OrderedRing.mul_pos a.pos (show 0 < -(A R d-v) by grind)
      grind
    grind
  · have one := congrArg (fun u => u*w.2) first
    have two := congrArg (fun u => u*w.1) second
    have := zero_right a.pos (b:=(A R d-v)*w.2-v*w.1) (by grind)
    grind

theorem FanTile.choice (a : FanTile d L z s T f g h w) (geo : Geometry R d)
    (sh : Short d) (tiles : Dissection d L k) (bound : k ≤ d.f)
    (G : Frame R (turn d)) : StartsB L ∨ BetaStep d z w := by
  have pos := a.not_gamma geo
  have obt := geo.obtuse
  have sz := a.sizes
  simp only [Sizes,Pair] at sz
  by_cases beta : dbl d (s,z*s) w = A R d+C R d-B R d
  · exact .inr (a.beta geo beta)
  · left
    apply a.alpha geo sh tiles bound G
    all_goals unfold dbl at *;grind

end Seam
