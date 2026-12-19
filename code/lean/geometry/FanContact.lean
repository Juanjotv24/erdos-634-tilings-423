import BoundaryEnds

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

def ray (z : R) : Point R := (1,z)
def O (R : Type) [Field R] : Point R := (0,0)

def Ready (L : List (Tile R)) (z : R) :=
  0 ≤ z ∧ (z = 0 ∨ Support L (O R) (ray z))

theorem ray_regular (tiles : Dissection d L k) (z : R) : Regular L (ray z) := by
  intro U lu l hl flat
  have := (tiles.shape U lu).normal l hl
  simp only [slope,ray,up] at flat ⊢
  intro bad
  have zero : l.y = 0 := by grind
  rw [zero] at flat
  grind

theorem ray_start (tiles : Dissection d L k) (pos : 0 < k) (ready : Ready L z) :
    ∃ T ∈ L, Start T (O R) (ray z) := by
  have rim : ∃ U ∈ L, Rim U (O R) (ray z) := by
    rcases ready with ⟨le,zero|support⟩
    · subst z
      exact base_rim tiles _ rfl ⟨Std.le_refl _,Std.le_refl _,
        by have := cast_pos (R:=R) pos;simp only [O];grind,.inl rfl⟩
    have cover : Covered L (O R) (ray z) := by
      have small := affine_pos (-(1+z)) (cast_pos (R:=R) pos)
      obtain ⟨e,he,bound⟩ := small
      refine ⟨e,he,fun s hs lt => ?_⟩
      have b := bound s hs lt
      refine ⟨(k:R)-(1+z)*s,by grind,fun t ht tiny => tiles.cover _ ?_⟩
      have := OrderedRing.mul_nonneg le (Std.le_of_lt hs)
      simp only [Delta,move,O,ray,up];grind
    exact rim_of_cover tiles.pack cover (backed_of_support support)
  obtain ⟨U,lu,h⟩ := rim
  refine ⟨U,lu,Rim.endpoint (ray_regular tiles z) lu h ?_⟩
  rintro ⟨V,lv,⟨a,_,_,_,ha,_,_,left,_⟩,_⟩
  have := tiles.tiling.fits V lv _ left
  simp only [move,O,ray] at this
  grind

structure FanTile (d : Lengths) (L : List (Tile R)) (z s : R)
    (T : Tile R) (f g h : Face R) (w : Point R) : Prop where
  mem : T ∈ L
  mark : Marked T f g h w (s,z*s) (O R)
  sizes : Sizes d (O R) (s,z*s) w
  pos : 0 < s
  le : 0 ≤ z
  nonneg : 0 ≤ w.1
  above : 0 < w.2-z*w.1
  enters : 0 < slope g (ray z)

theorem ray_tile (tiles : Dissection d L k) (pos : 0 < k) (ready : Ready L z) :
    ∃ s T f g h w, FanTile d L z s T f g h w := by
  obtain ⟨U,lu,rim,g,lg,gz,inc⟩ := ray_start tiles pos ready
  obtain ⟨f,lf,fz,flat⟩ := rim.1
  have rise := Rim.rise (ray_regular tiles z) lu rim f lf fz flat
  obtain ⟨h,w,q,p,m,len⟩ := choose_sizes (tiles.shape U lu) lf lg
    (by intro eq;subst g;grind)
  have fval (u : Point R) : val f u = slope f up*(u.2-z*u.1) := by
    simp only [val,ray,slope,O,up] at flat fz ⊢
    have id : f.x = -(f.y*z) := by grind
    rw [id];grind
  have gval (u : Point R) (a : val f u = 0) :
      u.2 = z*u.1 ∧ val g u = slope g (ray z)*u.1 := by
    have e := zero_right rise ((fval u).symm.trans a)
    have eq : u.2 = z*u.1 := by grind
    refine ⟨eq,?_⟩
    simp only [val,slope,ray,O,eq] at gz ⊢
    grind
  obtain ⟨py,pg⟩ := gval p m.third.2.1
  have px := zero_right inc (pg.symm.trans m.third.2.2)
  have pe : p = O R := by cases p;simp only [O,Prod.mk.injEq] at *;grind
  subst p
  obtain ⟨qy,qg⟩ := gval q m.second.2.2
  have ps : 0 < q.1 := positive_factor inc (by have a := m.second.1; rw [qg] at a; grind)
  have high : 0 < w.2-z*w.1 := positive_factor rise (by
    have a := m.first.1; rw [fval] at a;grind)
  have le := tiles.tiling.fits U lu _ m.cycle.cycle.closed_second
  refine ⟨q.1,U,f,g,h,w,lu,?_,?_,ps,ready.1,le,high,inc⟩
  · rw [← qy];exact m
  · rw [← qy];exact len

end Seam
