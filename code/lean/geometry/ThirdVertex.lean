import GapContact

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}

def gram (a b c : R) := 4*b*c-(b+c-a)*(b+c-a)

structure Geometry (R : Type) [Field R] [LT R] (d : Lengths) : Prop where
  pa : 0 < A R d
  pb : 0 < B R d
  distinct : A R d ≠ B R d
  obtuse : A R d + B R d < C R d
  area : 0 < gram (A R d) (B R d) (C R d)

theorem height_one {a b c x y : R}
    (area : 0 < gram a b c) (pos : 0 < y)
    (len : Pair (b*sq x+c*sq y+(b+c-a)*x*y)
      (b*sq (x-1)+c*sq y+(b+c-a)*(x-1)*y) c a) : y = 1 := by
  let D := b+c-a
  let E := 2*b*x+D*y
  have inv : 4*b*(b*sq x+c*sq y+D*x*y) - E*E = gram a b c*sq y := by
    simp only [gram,E,D,sq]; grind
  have eq : gram a b c*sq y = gram a b c := by
    rw [← inv]
    rcases len with ⟨l,r⟩|⟨l,r⟩
    · have h : E = D := by simp only [E,D,sq] at *; grind
      rw [h]
      unfold D
      rw [l]
      unfold gram
      grind
    · have h : E = 2*b-D := by simp only [E,D,sq] at *; grind
      rw [h]
      unfold D
      rw [l]
      unfold gram
      grind
  have z := zero_right area (b:=sq y-1) (by grind)
  have := OrderedRing.zero_lt_one (R:=R)
  exact sq_unique pos (by grind) (by unfold sq at *; grind)

theorem horizontal_options {a b c x y : R} (pb : 0 < b)
    (area : 0 < gram a b c) (pos : 0 < y)
    (len : Pair (b*sq x+c*sq y+(b+c-a)*x*y)
      (b*sq (x-1)+c*sq y+(b+c-a)*(x-1)*y) c a) :
    y = 1 ∧ (x = 0 ∨ b*x = a-c) := by
  have eq := height_one area pos len
  refine ⟨eq,?_⟩
  subst y
  rcases len with ⟨l,r⟩|⟨l,r⟩
  · left; apply zero_right pb; simp only [sq] at *; grind
  · right; simp only [sq] at *; grind

theorem AtSide.higher {t : R} (a : AtSide d T p horizontal t w f g h) :
    0 < w.2 - p.2 := by
  have flat := a.flat
  have rise := a.rise
  have z := a.marked.third.2.1
  have pos := a.marked.first.1
  apply positive_factor (a := w.2 - p.2) rise
  simp only [horizontal,up,slope,val] at *
  have eq : f.x = 0 := by grind
  rw [eq] at z pos
  grind

theorem third_vertex (geo : Geometry R d) (a : AtSide d T p horizontal 1 w f g h) :
    w.2 = p.2 + 1 ∧ (w.1 = p.1 ∨ w.1+1 < p.1) := by
  have sizes := a.sizes
  have ab := geo.distinct
  have bc : B R d ≠ C R d := by have := geo.obtuse;have := geo.pa;grind
  have base : distance2 d p (move p horizontal 1) = B R d := by
    rw [(step_distance d p 1).2]
    simp only [B,sq];grind
  have len : Pair (distance2 d p w) (distance2 d (move p horizontal 1) w)
      (C R d) (A R d) := by
    simp only [Sizes,base] at sizes
    grind
  have opt := horizontal_options (x := w.1-p.1) geo.pb geo.area a.higher (by
    simp only [distance2,horizontal,move,A,B,C] at len ⊢
    rw [show w.1-(p.1+1*1) = w.1-p.1-1 by grind, show p.2+0*1 = p.2 by grind] at len
    exact len)
  have bad := geo.obtuse
  have pos := geo.pb
  rcases opt with ⟨eq,yes|no⟩
  · grind
  · refine ⟨by grind,.inr ?_⟩
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (Std.le_of_lt pos) (show 0 ≤ w.1-p.1+1 by grind)
    grind

end Seam
