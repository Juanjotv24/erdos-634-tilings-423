import FanStep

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

def dbl (d : Lengths) (q w : Point R) :=
  distance2 d (O R) q + distance2 d (O R) w - distance2 d q w

def det (q w : Point R) := q.1*w.2 - q.2*w.1

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem determinant_formula (d : Lengths) (q w : Point R) :
    4*distance2 d (O R) q*distance2 d (O R) w - sq (dbl d q w) =
    gram (A R d) (B R d) (C R d)*sq (det q w) := by
  simp only [gram,dbl,det,distance2,O,A,B,C,sq]
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem projection_formulas (d : Lengths) (q w : Point R) :
    let D := B R d + C R d - A R d
    2*distance2 d (O R) q*w.1 =
      q.1*dbl d q w - (D*q.1+2*C R d*q.2)*det q w ∧
    2*distance2 d (O R) q*w.2 =
      q.2*dbl d q w + (2*B R d*q.1+D*q.2)*det q w := by
  simp only [dbl,det,distance2,O,A,B,C,sq]
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem sizes_gram (sz : Sizes d (O R) q w) :
    4*distance2 d (O R) q*distance2 d (O R) w - sq (dbl d q w) =
    gram (A R d) (B R d) (C R d) := by
  unfold dbl
  simp only [Sizes,Pair] at sz
  rcases sz with ⟨eq,⟨a,b⟩|⟨a,b⟩⟩|⟨eq,⟨a,b⟩|⟨a,b⟩⟩|⟨eq,⟨a,b⟩|⟨a,b⟩⟩ <;>
    rw [eq,a,b] <;> unfold gram sq <;> grind

theorem FanTile.area (a : FanTile d L z s T f g h w) (geo : Geometry R d) :
    det (s,z*s) w = 1 := by
  have pos : 0 < det (s,z*s) w := by
    have := OrderedRing.mul_pos a.pos a.above
    simp only [det];grind
  have eq := sizes_gram a.sizes
  rw [determinant_formula] at eq
  have H := zero_right geo.area (b:=sq (det (s,z*s) w)-1) (by grind)
  have := OrderedRing.zero_lt_one (R:=R)
  exact sq_unique pos (by grind) (by unfold sq at *;grind)

theorem FanTile.not_gamma (a : FanTile d L z s T f g h w) (geo : Geometry R d) :
    0 ≤ dbl d (s,z*s) w := by
  have wy : 0 ≤ w.2 := by
    have := OrderedRing.mul_nonneg a.le a.nonneg
    have := a.above
    grind
  have cpos : 0 < C R d := by have := geo.obtuse;have := geo.pa;have := geo.pb;grind
  have D : 0 < B R d + C R d - A R d := by have := geo.obtuse;have := geo.pb;grind
  have qy := OrderedRing.mul_nonneg a.le (Std.le_of_lt a.pos)
  have i := OrderedRing.mul_nonneg (Std.le_of_lt geo.pb)
    (OrderedRing.mul_nonneg (Std.le_of_lt a.pos) a.nonneg)
  have j := OrderedRing.mul_nonneg (Std.le_of_lt cpos) (OrderedRing.mul_nonneg qy wy)
  have l := OrderedRing.mul_nonneg (Std.le_of_lt D) (OrderedRing.mul_nonneg qy a.nonneg)
  have m := OrderedRing.mul_nonneg (Std.le_of_lt D)
    (OrderedRing.mul_nonneg (Std.le_of_lt a.pos) wy)
  simp only [dbl,distance2,O,A,B,C,sq] at i j l m ⊢
  grind

end Seam
