import Exhaustion

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}

/-- Squared Euclidean distance in the oblique chart.
    The basis vectors have lengths b and c, their difference length a. -/
def sq (x : R) := x*x

def distance2 (d : Lengths) (p q : Point R) : R :=
  let x := q.1 - p.1
  let y := q.2 - p.2
  sq (d.b:R)*sq x + sq (d.c:R)*sq y +
    (sq (d.b:R)+sq (d.c:R)-sq (d.a:R))*x*y

def norm2 (u : Point R) := sq u.1 + sq u.2
def diff (u v : Point R) : Point R := (u.1-v.1,u.2-v.2)
def linear (u v p : Point R) : Point R :=
  (p.1*u.1+p.2*v.1,p.1*u.2+p.2*v.2)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem chart_identity (hb : norm2 u = sq (d.b:R))
    (hc : norm2 v = sq (d.c:R)) (ha : norm2 (diff v u) = sq (d.a:R)) :
    distance2 d p q = norm2 (diff (linear u v q) (linear u v p)) := by
  unfold distance2
  rw [← hb,← hc,← ha]
  simp only [norm2,linear,diff,sq]
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem distance_symm (d : Lengths) (p q : Point R) :
    distance2 d p q = distance2 d q p := by
  simp only [distance2,sq]
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem step_distance (d : Lengths) (p : Point R) (t : R) :
    distance2 d p (move p diagonal t) = sq ((d.a:R)*t) ∧
    distance2 d p (move p horizontal t) = sq ((d.b:R)*t) := by
  simp only [diagonal,horizontal,move,distance2,sq]
  grind

theorem sq_unique {x y : R} (hx : 0 < x) (hy : 0 ≤ y)
    (eq : sq x = sq y) : x = y := by
  unfold sq at eq
  have pos : 0 < x+y := by grind
  by_cases lt : x < y
  · have := OrderedRing.mul_pos (show 0 < y-x by grind) pos
    grind
  by_cases gt : y < x
  · have := OrderedRing.mul_pos (show 0 < x-y by grind) pos
    grind
  grind

theorem recover_parameter {n m : Nat} {s t : R} (pos : 0 < t)
    (step : (m:R)*s = 1) (eq : sq ((m:R)*t) = sq (n:R)) : t = (n:R)*s := by
  have mp := OrderedRing.natCast_nonneg (R:=R) (a:=m)
  have pm : 0 < (m:R) := by
    have := OrderedRing.zero_lt_one (R:=R)
    by_cases z : (m:R) = 0
    · rw [z] at step; grind
    grind
  have len := sq_unique (OrderedRing.mul_pos pm pos) OrderedRing.natCast_nonneg eq
  calc
    _ = t*((m:R)*s) := by rw [step]; grind
    _ = ((m:R)*t)*s := by grind
    _ = _ := by rw [len]

end Seam
