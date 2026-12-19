import JointMetric

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

variable {z b u : R}
def MoveTo (z t : R) :=
  (930-512*z)*t = 450 ∨ (512-512*z)*t = 450-418*z ∨
    (450-512*z)*t = 450-480*z

theorem Blade.follow (d : Blade L z b T f g h w) (a : Tiled L U K)
    (cut : Fence L u) (lo : z < u) :
    ∃ t : R, z < t ∧ t ≤ u ∧ Support (fan L) (O R) (ray t) ∧ MoveTo z t ∧
      (z = 0 → b = 1 → 31*t=15 ∨ t=1) := by
  have high := d.above
  have le := d.no_skip cut lo
  have x : 0 < w.1 := by
    by_cases h : 0 < w.1
    · exact h
    have eq : w.1=0 := by have := d.nonneg;grind
    rw [eq] at high le;grind
  let t := w.2*w.1⁻¹
  have eq : w.2=t*w.1 := by
    have := Field.mul_inv_cancel (a:=w.1) (by grind)
    unfold t;grind
  have lt : 0 < t-z := positive_factor x (by grind)
  have hi : t ≤ u := by
    by_cases bad : u<t
    · have := OrderedRing.mul_pos (show 0<t-u by grind) x;grind
    grind
  refine ⟨t,by grind,hi,d.advance a x eq,?_⟩
  obtain ⟨c,opts,rot⟩ := d.turn
  have step : (465+c-512*z)*t = 450+(c-465)*z := by
    have := zero_right x (b:=(465+c-512*z)*t - (450+(c-465)*z)) (by grind)
    grind
  unfold MoveTo;grind

def Forbidden (u : R) := 256*u = 225 ∨ 256*u = 209 ∨ 7936*u = 10575

/-- Abstract the local geometry into a reusable successor rule. -/
def Progress (L : List (Tile R)) (u : R) :=
  ∀ z, z < u → Support (fan L) (O R) (ray z) →
    ∃ t : R, z < t ∧ t ≤ u ∧ Support (fan L) (O R) (ray t) ∧ MoveTo z t

theorem progress (a : Tiled L U K) (pu : 0 < U) (pk : 0 < K)
    (cut : Fence L u) : Progress L u := by
  intro z lt sup
  obtain ⟨_,_,_,_,_,_,d⟩ := blade_start a (.inl pu) pk sup
  obtain ⟨t,gt,le,bk,opt,_⟩ := d.follow a cut lt
  exact ⟨t,gt,le,bk,opt⟩

end Forced
