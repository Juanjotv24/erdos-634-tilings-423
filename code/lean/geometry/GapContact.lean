import VertexData

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}

theorem closed_blend {s : R} (a : Closed T p) (b : Closed T q)
    (hs : 0 < s) (small : s < 1) : Closed T (blend p q s) := by
  intro l hl
  rw [blend_val]
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-s by grind) (a l hl)
  have := OrderedRing.mul_nonneg (Std.le_of_lt hs) (b l hl)
  grind

/-- A closed point of a solid tile cannot lie strictly inside a different tile. -/
theorem touch {U : Tile R} (pack : Packing L) (lt : T ∈ L) (lu : U ∈ L)
    (shape : Shape d T) (closed : Closed T p) (inside : Inside U p) : T = U := by
  obtain ⟨q,hq⟩ := shape.solid
  have near : Soon fun t => Inside U (blend p q t) := by
    apply eventually_all U (fun l t => 0 < val l (blend p q t))
    intro l hl
    apply (affine_pos (val l q - val l p) (inside l hl)).mono
    intro t pos
    rw [blend_val]
    grind
  have small : Soon fun t : R => t < 1 := ⟨1, OrderedRing.zero_lt_one, fun _ _ h => h⟩
  obtain ⟨s,hs,a,b⟩ := (near.both small).sample
  refine pack T lt U lu _ ?_ a
  intro l hl
  rw [blend_val]
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-s by grind) (closed l hl)
  have := OrderedRing.mul_pos hs (hq l hl)
  grind

/-- The right direct tile blocks a diagonal edge already in progress.
    The vertical common ray itself need not be an interior ray. -/
theorem right_cut (pack : Packing L) (right : direct p.1 p.2 ∈ L) :
    ¬ Through L p diagonal := by
  rintro ⟨T,lt,a,_⟩
  have small : Soon fun t : R => t < 1 := ⟨1, OrderedRing.zero_lt_one, fun _ _ h => h⟩
  obtain ⟨t,ht,inside,lo⟩ := (a.enters.both small).sample
  have room : Soon fun s : R => s < 1-t := ⟨1-t,by grind,fun _ _ h => h⟩
  obtain ⟨s,hs,ok,hi⟩ := ((inside.tiny horizontal).both room).sample
  have eq := pack T lt _ right _ ok (by
    simp only [Inside,direct,List.forall_mem_cons,val,move,horizontal,up];grind)
  obtain ⟨_,r,_,_,_,hr,_,_,b,_⟩ := a
  rw [eq] at b
  simp only [Closed,direct,List.forall_mem_cons,val,move,diagonal] at b
  grind

theorem gap_start (tiles : Dissection d L k) (room : Room (k:R) p diagonal)
    (left : direct (p.1-1) p.2 ∈ L) (right : direct p.1 p.2 ∈ L) :
    ∃ T ∈ L, Start T p diagonal := by
  have supp := direct_support left (Std.le_refl (0:R)) OrderedRing.zero_lt_one
  rw [show (p.1-1+1-0,p.2+0) = p by cases p; simp only [Prod.mk.injEq]; grind] at supp
  exact starts tiles.pack (tiles.tiling.regular (.inr rfl)) (tiles.tiling.covered room)
    (backed_of_support supp) (right_cut tiles.pack right)

theorem gap_side (tiles : Dissection d L k) {r n i : Nat}
    (row : (diagram F L k).row r n) (pos : 0 < i) (lt : i < n) :
    ∃ T ∈ L, ∃ t w f g h, AtSide d T ((i:R),(r:R)) diagonal t w f g h := by
  have sum := cast_less (R:=R) (show i+r < k by have := row.1; omega)
  rw [Semiring.natCast_add] at sum
  have room : Room (k:R) ((i:R),(r:R)) diagonal :=
    ⟨OrderedRing.natCast_nonneg,OrderedRing.natCast_nonneg,sum,.inr ⟨rfl,cast_pos pos⟩⟩
  have eq : (i:R) - 1 = ((i-1:Nat):R) := by
    have e := Semiring.natCast_succ (α:=R) (i-1)
    rw [show i-1+1 = i by omega] at e
    grind
  obtain ⟨T,ltT,s⟩ := gap_start tiles room (by
    dsimp only; rw [eq]; exact row.2.1 (i-1) (by omega)) (row.2.1 i lt)
  exact ⟨T,ltT,at_start (tiles.shape T ltT) (.inr rfl) s⟩

end Seam
