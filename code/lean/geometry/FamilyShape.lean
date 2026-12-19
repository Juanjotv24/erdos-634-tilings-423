import RowLift

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}

theorem distinct_squares (sh : Short d) (hf : 1 < d.f) (ap : 0 < d.a) :
    A R d ≠ B R d := by
  intro eq
  have ab := sq_unique (cast_pos (R:=R) ap) OrderedRing.natCast_nonneg eq
  have equal : d.a = d.b := by
    by_cases h : d.a < d.b
    · have := cast_less (R:=R) h; grind
    by_cases g : d.b < d.a
    · have := cast_less (R:=R) g; grind
    omega
  have h := sh.a (x:=0) (y:=1) (z:=0) hf (by simp [total,equal])
  omega

theorem geometry_of_family {e f : Nat} (he : 0 < e) (hf : e < f)
    (sh : Short d) (da : d.a = e*f) (db : d.b = f^2-e^2)
    (dc : d.c = f^2) (df : d.f = f) : Geometry R d := by
  have ap : 0 < d.a := by rw [da]; exact Nat.mul_pos he (by omega)
  have bp : 0 < d.b := by
    rw [db]; exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hf (by decide))
  have ep := cast_pos (R:=R) he
  have fp := cast_pos (R:=R) (show 0 < f by omega)
  have cp := cast_pos (R:=R) bp
  have e2 := OrderedRing.mul_pos ep ep
  have f2 := OrderedRing.mul_pos fp fp
  have b2 := OrderedRing.mul_pos cp cp
  have a0 := cast_pos (R:=R) ap
  have ea : (d.a:R) = (e:R)*(f:R) := by rw [da,Semiring.natCast_mul]
  have ec : (d.c:R) = (f:R)*(f:R) := by rw [dc,Nat.pow_two,Semiring.natCast_mul]
  have eb : (d.b:R) = (f:R)*(f:R)-(e:R)*(e:R) := by
    have le := Nat.pow_lt_pow_left (n:=2) hf (by decide)
    have h : d.b+e^2 = f^2 := by rw [db]; omega
    have H := congrArg (fun n : Nat => (n:R)) h
    simp only [Nat.pow_two,Semiring.natCast_add,Semiring.natCast_mul] at H
    grind
  refine ⟨OrderedRing.mul_pos a0 a0,b2,distinct_squares sh (by omega) ap,?_,?_⟩
  · have := OrderedRing.mul_pos e2 cp
    simp only [A,B,C,sq,ea,eb,ec] at *
    grind
  · have gt : 0 < 4*((f:R)*(f:R))-(e:R)*(e:R) := by grind
    have pos := OrderedRing.mul_pos b2 (OrderedRing.mul_pos e2 gt)
    simp only [gram,A,B,C,sq,ea,eb,ec] at pos ⊢
    grind

end Seam
