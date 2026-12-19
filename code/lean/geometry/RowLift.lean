import Orientation

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}

/-- Endpoints of the previous segment forbid starting in the
    middle of a longer side. In particular a b-sized fragment
    of a c-side cannot masquerade as a whole b-side. -/
theorem segment_at {D : Track R} {n i : Nat} (pack : Packing L)
    (walk : Walk L D d i (List.replicate n Edge.b)) (first : Cut L D i)
    (x : Nat) (lt : x < n) :
    Cut L D (i+x*d.b) ∧ Piece L D d (i+x*d.b) .b := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ,Walk] at walk
    cases x with
    | zero => simpa only [Nat.zero_mul,Nat.add_zero] using And.intro first walk.1
    | succ x =>
      have next := ih walk.2 (Piece.stop pack walk.1) x (by omega)
      rw [Nat.succ_mul,show i+(x*d.b+d.b) = i+length d .b+x*d.b by simp only [length];omega]
      exact next

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem level_point (F : Frame R d) (r x : Nat) :
    point (level F r) (x*d.b) = ((x:R),(r:R)) := by
  simp only [point,level,move,horizontal,dist,Semiring.natCast_mul,Prod.mk.injEq]
  rw [Semiring.mul_assoc (x:R) _ F.db,F.stepB]
  grind

theorem row_tiles (geo : Geometry R d) (tiles : Dissection d L k)
    (norm : Canonical L) {r n : Nat}
    (walk : Walk L (level F r) d 0 (List.replicate n Edge.b)) :
    ∀ x : Nat, x < n → direct (x:R) (r:R) ∈ L := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro lt
    have first := left_stop tiles.tiling.fits rfl (origin F r)
    obtain ⟨cut,T,ltT,full⟩ := segment_at tiles.pack walk first x lt
    unfold Cut at cut
    rw [Nat.zero_add,level_point] at cut full
    rw [show dist (level F r) (length d .b) = 1 from F.stepB] at full
    have before : (x:R) = 0 ∨ direct ((x:R)-1) (r:R) ∈ L := by
      cases x with
      | zero => exact .inl Semiring.natCast_zero
      | succ y =>
        right
        rw [Semiring.natCast_succ,show (y:R)+1-1 = (y:R) by grind]
        exact ih y (by omega) (by omega)
    obtain ⟨f,g,h,m⟩ := orient_side geo tiles ltT full cut before
    exact (norm.lower ltT m) ▸ ltT

theorem lift_proved (geo : Geometry R d) (tiles : Dissection d L k)
    (norm : Canonical L) {r n : Nat}
    (floor : (diagram F L k).floor r n (List.replicate n Edge.b)) :
    (diagram F L k).row r n :=
  ⟨floor.1,row_tiles geo tiles norm floor.2.1,floor.2.2.2⟩

end Seam
