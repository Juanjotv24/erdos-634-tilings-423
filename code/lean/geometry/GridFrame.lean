import BankGeometry

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast

/-- Coordinates in units of one b-step horizontally and one
    c-step vertically. Along a diagonal an a-step is (-1,1). -/
structure Frame (R : Type) [Field R] [LT R] (d : Lengths) where
  da : R
  db : R
  pa : 0 < da
  pb : 0 < db
  stepA : (d.a : R)*da = 1
  stepB : (d.b : R)*db = 1

variable {d : Lengths} (F : Frame R d)

def along (r m : Nat) : Track R := ⟨(m,r), diagonal,F.da,F.pa⟩
def level (r : Nat) : Track R := ⟨(0,r),horizontal,F.db,F.pb⟩

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem node (r m j : Nat) (le : j ≤ m) :
    point (along F r m) (j*d.a) = point (level F (r+j)) ((m-j)*d.b) := by
  have E : (m:R) = ((m-j:Nat):R) + (j:R) := by
    rw [← Semiring.natCast_add,Nat.sub_add_cancel le]
  simp only [point,move,dist,along,level,diagonal,horizontal,
    Semiring.natCast_mul,Semiring.natCast_add,Prod.mk.injEq]
  rw [Semiring.mul_assoc (j:R) _ F.da,F.stepA,
    Semiring.mul_assoc ((m-j:Nat):R) _ F.db,F.stepB]
  grind

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem origin (r : Nat) : (point (level F r) 0).1 = 0 := by
  simp only [point,move,level,dist,Semiring.natCast_zero]
  grind

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem last_node (r m : Nat) : (point (along F r m) (m*d.a)).1 = 0 := by
  rw [node F r m m (Nat.le_refl _),Nat.sub_self,Nat.zero_mul,origin]

end Seam
