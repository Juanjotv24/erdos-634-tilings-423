import Reframe

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}


def baseShift (b : R) : Change R where
  old p := (p.1+b,p.2)
  new p := (p.1-b,p.2)
  face f := ⟨f.x,f.y,f.z+f.x*b⟩
  y _ := rfl
  inv := by intro p;cases p;simp only [Prod.mk.injEq];grind
  rev := by intro p;cases p;simp only [Prod.mk.injEq];grind
  metric := by intro p q;rw [translated,translated];unfold sq;grind
  eval := by intro l p;simp only [val];grind

def skew (R : Type) [Field R] : R := 465*(256:R)⁻¹

theorem skew_eq (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] : 256*skew R=465 := by
  have := Field.mul_inv_cancel (a:=(256:R)) (by grind)
  unfold skew;grind

def baseReverse (b : R) : Change R where
  old p := (b-p.1-skew R*p.2,p.2)
  new p := (b-p.1-skew R*p.2,p.2)
  face f := ⟨-f.x,f.y-skew R*f.x,f.z+f.x*b⟩
  y _ := rfl
  inv := by intro p;cases p;simp only [Prod.mk.injEq];grind
  rev := by intro p;cases p;simp only [Prod.mk.injEq];grind
  metric := by
    intro p q
    have := skew_eq R
    rw [translated,translated]
    unfold sq;grind
  eval := by intro l p;simp only [val];grind

theorem shift_tiled (a : Tiled L 0 K) (b : R) :
    Tiled ((baseShift b).chart L) (16*b) (K-b) := by
  have := a.base
  apply Change.tiled _ a (by grind)
  intro p;simp only [Target,baseShift];grind

theorem reverse_tiled (a : Tiled L 0 K) (b : R) :
    Tiled ((baseReverse b).chart L) (141-16*b) b := by
  apply Change.tiled _ a (by grind)
  intro p
  have := a.base
  have e := skew_eq R
  have d : 256*(skew R*p.2)=465*p.2 := by grind
  simp only [Target,baseReverse];grind

theorem mirror_of_maps (c d : Change R)
    (eq : ∀ x y, c.old (x,y)=d.old (-x-skew R*y,y)) :
    Mirrors (c.chart L) (d.chart L) := by
  refine ⟨skew R,skew_eq R,?_⟩
  intro T lt
  obtain ⟨_,lv,rfl⟩ := List.mem_map.mp lt
  obtain ⟨D,ld,rfl⟩ := List.mem_map.mp lv
  refine ⟨_,d.mem ld,?_⟩
  intro x y i
  have old := (c.region D _).2.mp (((rewrite_spec _).1.2 _).mpr i)
  apply ((rewrite_spec _).1.2 _).mp
  apply (d.region D _).2.mpr
  rw [← eq];exact old

theorem other_length {m : Letter}
    (a : AtSide tileSize T p horizontal t w f g h)
    (len : 16*t=(m.width:R))
    (opp : distance2 tileSize (move p horizontal t) w=(m.opposite:R)) :
    distance2 tileSize p w=(m.rev.opposite:R) := by
  have s := (h_data a).2.2
  unfold Pair at s
  have d : 256*sq t=(m.width:R)*(m.width:R) := by rw [← len];unfold sq;grind
  rw [d,opp] at s
  cases m with
  | left b | right b | big b =>
    cases b <;> simp only [Letter.width,Letter.four,Letter.shortB,Letter.opposite,Letter.rev,
      Bool.toNat,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false] at s ⊢ <;> grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem swap_sizes (sz : Sizes tileSize p q w) : Sizes tileSize q p w := by
  simp only [Sizes,Pair] at *
  rw [distance_symm tileSize q p];grind

end Forced
