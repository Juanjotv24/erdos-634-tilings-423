import FanIntegers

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

variable {x y : Nat}

theorem beta_integer (step : BetaStep d z w) (line : (x:R)*z = (y:R)) :
    nextY d x y ≤ d.a^2*x ∧
    ((nextX d x y:R)*w.2 = (nextY d x y:R)*w.1) := by
  let v := B R d+C R d*z
  have Y : (nextY d x y:R) = (x:R)*v := by
    simp only [v,nextY,B,C,sq,Nat.pow_two,Semiring.natCast_add,Semiring.natCast_mul]
    rw [← line];grind
  have X : ((d.a^2*x:Nat):R) = (x:R)*A R d := by
    simp only [A,sq,Nat.pow_two,Semiring.natCast_mul];grind
  obtain ⟨le,eq,_⟩ := step
  have bound : nextY d x y ≤ d.a^2*x := by
    by_cases bad : d.a^2*x < nextY d x y
    · have lt := cast_less (R:=R) bad
      rw [Y,X] at lt
      have := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R:=R) (a:=x)) le
      unfold v at lt
      grind
    omega
  have sum : nextX d x y + nextY d x y = d.a^2*x := Nat.sub_add_cancel bound
  have cast := congrArg (fun u : Nat => (u:R)) sum
  simp only [Semiring.natCast_add] at cast
  rw [Y,X] at cast
  have e : (nextX d x y:R) = (x:R)*(A R d-v) := by grind
  refine ⟨bound,?_⟩
  rw [e,Y]
  rw [Semiring.mul_assoc,Semiring.mul_assoc]
  exact congrArg (fun t => (x:R)*t) eq

theorem following_ray (tiles : Dissection d L k)
    (a : FanTile d L z s T f g h w) (step : BetaStep d z w)
    (px : 0 < x) (eq : (x:R)*w.2 = (y:R)*w.1) :
    ∃ t : R, (x:R)*t = (y:R) ∧ Ready L t := by
  have xp := cast_pos (R:=R) px
  have wp : 0 < w.1 := by
    have := OrderedRing.mul_pos xp step.2.2
    have le := a.nonneg
    by_cases zero : w.1 = 0
    · rw [zero] at eq;grind
    grind
  let t := (x:R)⁻¹*(y:R)
  have e : (x:R)*t = (y:R) := by
    unfold t
    rw [← Semiring.mul_assoc,Field.mul_inv_cancel (by grind)]
    grind
  have prod : (x:R)*(w.2-t*w.1) = 0 := by
    have aux := congrArg (fun u => u*w.1) e
    grind
  exact ⟨t,e,a.advance tiles wp (by have := zero_right xp prod;grind)⟩

theorem corner_b (modu : Modulus d) (geo : Geometry R d) (sh : Short d)
    (tiles : Dissection d L k) (pos : 0 < k) (bound : k ≤ d.f)
    (G : Frame R (turn d)) : StartsB L := by
  apply Classical.byContradiction
  intro no
  have go : ∀ i : Nat, ∃ (x y : Nat) (z : R), 0 < x ∧ ¬ d.f ∣ x ∧
      (x:R)*z = (y:R) ∧ Ready L z ∧ i*x ≤ d.a^2*y := by
    intro i
    induction i with
    | zero =>
      refine ⟨1,0,0,by decide,?_,?_,⟨Std.le_refl _,.inl rfl⟩,by simp⟩
      · rw [Nat.dvd_one]; have := modu.large;omega
      · rw [Semiring.natCast_zero]; grind
    | succ i ih =>
      obtain ⟨x,y,z,_,nd,line,ready,height⟩ := ih
      obtain ⟨s,U,l,g,h,w,a⟩ := ray_tile tiles pos ready
      have step := (a.choice geo sh tiles bound G).resolve_left no
      obtain ⟨le,eq⟩ := beta_integer step line
      obtain ⟨px,nd'⟩ := next_bound modu nd le
      obtain ⟨t,nt,rdy⟩ := following_ray tiles a step px eq
      exact ⟨_,_,_,px,nd',nt,rdy,increase modu height⟩
  obtain ⟨x,y,z,px,_,line,ready,height⟩ := go (d.a^2+1)
  obtain ⟨s,U,l,g,h,w,a⟩ := ray_tile tiles pos ready
  have step := (a.choice geo sh tiles bound G).resolve_left no
  exact finite_fan modu px height (beta_integer step line).1

end Seam
