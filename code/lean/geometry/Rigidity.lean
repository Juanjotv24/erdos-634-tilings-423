import FanTermination
import UnitCheck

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

theorem positive_scale (tiles : Dissection d L k) : 0 < k := by
  by_cases z : k = 0
  · subst k
    have zero := Semiring.natCast_zero (α:=R)
    have le : Delta ((0:Nat):R) (O R) := by simp only [Delta,O,zero];grind
    obtain ⟨U,lu,_⟩ := tiles.cover _ le
    obtain ⟨p,hp⟩ := (tiles.shape U lu).solid
    have here := tiles.inside U lu _ (fun l hl => Std.le_of_lt (hp l hl))
    obtain ⟨t,ht,inside⟩ := (hp.tiny up).sample
    have there := tiles.inside U lu _ (fun l hl => Std.le_of_lt (inside l hl))
    simp only [Delta,move,up,zero] at here there
    grind
  omega

theorem caps_proved (F : Frame R d) (G : Frame R (turn d))
    (modu : Modulus d) (geo : Geometry R d) (sh : Short d)
    (tiles : Dissection d L k) (bound : k ≤ d.f) : Caps d (diagram F L k) k where
  start := by
    have pos := positive_scale tiles
    obtain ⟨T,lt,side⟩ := corner_b modu geo sh tiles pos bound G
    exact start_from_b sh tiles bound pos lt side
  peel := fun sum gt _ gaps => peel_proved sh tiles bound sum gt gaps

/-- Rigidity, including the endpoint k=f. No assumptions on the boundary. -/
theorem rigidity (F : Frame R d) (G : Frame R (turn d)) (modu : Modulus d)
    (geo : Geometry R d) (sh : Short d) (pa : 0 < d.a)
    (tiles : Dissection d L k) (bound : k ≤ d.f) : GeometricGrid L k :=
  geometric_grid sh pa geo tiles bound
    (caps_proved F G modu geo sh (normalized_dissection tiles) bound)

theorem family_rigidity {e f : Nat} (he : 0 < e) (hf : e < f)
    (cop : Nat.Coprime e f) (da : d.a = e*f) (db : d.b = f^2-e^2)
    (dc : d.c = f^2) (df : d.f = f) (sh : Short d)
    (tiles : Dissection d L k) (bound : k ≤ f) : GeometricGrid L k := by
  have modu := family_modulus he hf cop da db dc df
  have geo := geometry_of_family (R:=R) he hf sh da db dc df
  have pa : 0 < d.a := by rw [da]; exact Nat.mul_pos he (by omega)
  exact rigidity (calibrated R d pa modu.bp)
    (calibrated R (turn d) pa (Nat.lt_trans pa modu.ac))
    modu geo sh pa tiles (by omega)

theorem fixed_rigidity (tiles : Dissection fixed L k) (bound : k ≤ 4) :
    GeometricGrid L k :=
  family_rigidity (e:=1) (f:=4) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl fixed_short tiles bound

theorem unit_test : GeometricGrid (singleton R) 1 :=
  fixed_rigidity (unit_dissection fixed) (by decide)

end Seam
