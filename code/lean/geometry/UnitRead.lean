import TileProjection

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
variable {v n : Point R} {A B C : Tile R}
variable {d i j l : Pt} {k b₁ b₂ : Int} {r : Point R}

theorem read_exists (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (i : Pt) (u : Nat) :
    ∃ p : Point R, Reads u i p := by
  let y := (D*15:R)⁻¹*(4*(i.2:R))
  let x := (D*256:R)⁻¹*(16*(i.1:R)-(D:R)*(16*(u:R)+225*y))
  have b : (D:R)*15*y=4*(i.2:R) := by
    unfold y;rw [← Semiring.mul_assoc,Field.mul_inv_cancel (by unfold D;grind)];grind
  have a : (D:R)*256*x=16*(i.1:R)-(D:R)*(16*(u:R)+225*y) := by
    unfold x;rw [← Semiring.mul_assoc,Field.mul_inv_cancel (by unfold D;grind)];grind
  refine ⟨(x,y),?_,?_⟩ <;> dsimp only <;> grind

theorem point_unique (rp : Reads u i p) (rq : Reads u i q) : p=q := by
  simp only [Reads,D] at *
  exact Prod.ext (by grind) (by grind)

theorem read_back (rv : Reads 0 d v) : Reads 0 (mul (-1) d) (back v) := by
  simp only [Reads,mul,back,Ring.intCast_mul,Ring.intCast_neg] at *;grind

theorem unit_read (rv : Reads 0 d v) (normed : norm d=4*D*D) : UnitDir v := by
  have eq := congrArg (fun z : Int => (z:R)) normed
  simp only [norm,D,Ring.intCast_add,Ring.intCast_mul] at eq
  have a : (d.1:R)=295147905179352825856*(256*v.1+225*v.2) ∧
      (d.2:R)=1180591620717411303424*15*v.2 := by
    simp only [Reads,D] at rv;grind
  rw [a.1,a.2] at eq
  unfold UnitDir;grind

theorem read_move (rp : Reads u i p) (rv : Reads 0 d v) (k : Int) :
    Reads u (plus i (mul k d)) (move p v (k:R)) := by
  have a := congrArg (fun z => z*(k:R)) rv.1
  have b := congrArg (fun z => z*(k:R)) rv.2
  simp only [Reads,plus,mul,move,Ring.intCast_add,Ring.intCast_mul] at *;grind

theorem read_third (rp : Reads u i p) (rv : Reads 0 d v) (kp : 0<(k:R))
    (ok : mul (2*k) j=thirdNumer k b₁ b₂ d)
    (x : 2*(k:R)*(w.1-p.1) = ((k:R)*k+(b₁:R)*b₁-(b₂:R)*b₂)*v.1 - 465*v.1 - 450*v.2)
    (y : 2*(k:R)*(w.2-p.2) = ((k:R)*k+(b₁:R)*b₁-(b₂:R)*b₂)*v.2 + 512*v.1 + 465*v.2) :
    Reads u (plus i j) w := by
  have e := congrArg (fun z : Pt => (z.1:R)) ok
  have f := congrArg (fun z : Pt => (z.2:R)) ok
  simp only [thirdNumer,mul,plus,Ring.intCast_mul,Ring.intCast_add,
    Ring.intCast_sub,Ring.intCast_neg] at e f
  have rv' : (d.1:R)=295147905179352825856*(256*v.1+225*v.2) ∧
      (d.2:R)=1180591620717411303424*15*v.2 := by
    simp only [Reads,D] at rv;grind
  rw [rv'.1,rv'.2] at e f
  have ex : 16*(j.1:R)=(D:R)*(256*(w.1-p.1)+225*(w.2-p.2)) := by
    have := zero_right kp (b:=16*(j.1:R)-(D:R)*(256*(w.1-p.1)+225*(w.2-p.2)))
      (by unfold D;grind)
    grind
  have ey : 4*(j.2:R)=(D:R)*15*(w.2-p.2) := by
    have := zero_right kp (b:=4*(j.2:R)-(D:R)*15*(w.2-p.2)) (by unfold D;grind)
    grind
  simp only [Reads,plus,Ring.intCast_add] at rp ⊢
  grind

end Trace423
