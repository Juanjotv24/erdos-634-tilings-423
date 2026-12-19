import JointChart

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

variable {z b u : R}

structure Blade (L : List (Tile R)) (z b : R) (T : Tile R) (f g h : Face R) (w : Point R) : Prop where
  mem : T ∈ fan L
  mark : Marked T f g h w (b,z*b) (O R)
  sizes : Sizes fixed (O R) (unspin (b,z*b)) (unspin w)
  pos : 0 < b
  nonneg : 0 ≤ w.1
  above : 0 < w.2-z*w.1
  enters : 0 < slope g (ray z)

theorem blade_start (a : Tiled L U K) (pu : 0 < U ∨ U=0 ∧ 256*z<209) (pk : 0 < K)
    (support : Support (fan L) (O R) (ray z)) :
    ∃ b T f g h w, Blade L z b T f g h w := by
  have cut : ¬ Through (fan L) (O R) (ray z) := by
    rintro ⟨V,lv,⟨t,_,_,_,ha,_,_,left,_⟩,_⟩
    have := fan_fits a lv left
    simp only [move,O,ray] at this;grind
  obtain ⟨V,lu,rim,g,lg,gz,inc⟩ := starts (fan_pack a.pack) (fan_regular a z)
    (fan_cover a z pu pk) (backed_of_support support) cut
  obtain ⟨f,lf,fz,flat⟩ := rim.1
  have rise := Rim.rise (fan_regular a z) lu rim f lf fz flat
  obtain ⟨h,w,q,p,m,len⟩ := fan_choose a lu lf lg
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
  have le := fan_fits a lu m.cycle.cycle.closed_second
  refine ⟨q.1,V,f,g,h,w,lu,?_,?_,ps,le,high,inc⟩
  · rw [← qy];exact m
  · rw [← qy];rw [show unspin (O R)=O R by simp only [unspin,O,Prod.mk.injEq];grind] at len;exact len


theorem Blade.advance (a : Blade L z b T f g h w)
    (tiles : Tiled L U K) (x : 0 < w.1) (eq : w.2 = t*w.1) :
    Support (fan L) (O R) (ray t) := by
  have high := a.above
  rw [eq] at high
  have lt : 0 < t-z := positive_factor x (by grind)
  have zero := a.mark.third.2.2
  have gw := a.mark.first.2.1
  have flat : slope g (ray t) = 0 := by
    apply zero_right x
    simp only [val,slope,ray,O,eq] at gw zero ⊢
    grind
  have dec : 0 < slope g down := by
    apply positive_factor lt
    have := a.enters
    simp only [slope,down,ray] at this flat ⊢
    grind
  have pw : move (O R) (ray t) w.1 = w := by
    cases w
    simp only [O,move,ray,Prod.mk.injEq] at *
    grind
  obtain ⟨u,ok⟩ := fan_solid tiles a.mem
  let b := t*u.1-u.2
  have bp : 0 < b := by
    apply positive_factor dec
    have gt := ok g ((a.mark.faces g).mpr (by simp))
    simp only [val,slope,down,ray,O,b] at gt flat zero ⊢
    have e : g.x = -(g.y*t) := by grind
    rw [e] at gt
    grind
  have eu : move (move (O R) (ray t) u.1) down b = u := by
    cases u
    simp only [move,O,ray,down,b,Prod.mk.injEq];grind
  exact ⟨T,a.mem,w.1,u.1,b,x,bp,a.mark.cycle.closed_second,
    by rw [pw];exact a.mark.cycle.cycle.closed_second,by rw [eu]; exact ok,
    g,(a.mark.faces g).mpr (by simp),zero,flat⟩


/-- A ray that cannot run through the interior of a single tile at U. -/
def Fence (L : List (Tile R)) (u : R) :=
  ∀ T ∈ fan L, ¬ Soon fun t => Inside T (move (O R) (ray u) t)

theorem Blade.no_skip (a : Blade L z b T f g h w) (cut : Fence L u)
    (lt : z < u) : w.2 ≤ u*w.1 := by
  apply Classical.byContradiction
  intro bad
  have high := a.above
  have zero := a.mark.third.2.1
  have fw := a.mark.first.1
  have fq := a.mark.second.2.2
  have gw := a.mark.first.2.1
  have gz := a.mark.third.2.2
  have fx : f.x = -(f.y*z) := by
    have := zero_right a.pos (b:=f.x+f.y*z) (by simp only [val,O] at zero fq;grind)
    grind
  have fy : 0 < f.y := positive_factor high (by
    simp only [val,O] at fw zero;rw [fx] at fw;grind)
  have sf : 0 < slope f (ray u) := by
    have := OrderedRing.mul_pos fy (show 0 < u-z by grind)
    simp only [slope,ray];grind
  have sg : 0 < slope g (ray u) := by
    have inc := a.enters
    by_cases p : 0 < w.1
    · have neg : 0 < -g.y := positive_factor high (by
        have m' := OrderedRing.mul_pos inc p
        simp only [slope,ray,val,O] at gw gz m';grind)
      have m := OrderedRing.mul_pos neg (show 0 < w.2-u*w.1 by grind)
      apply positive_factor p
      simp only [val,O,slope,ray] at gw gz ⊢;grind
    have wx : w.1=0 := by have := a.nonneg;grind
    simp only [val,O,wx] at gw gz high
    have gy := zero_right (show 0 < w.2 by grind) (b:=g.y) (by grind)
    simp only [slope,ray,gy] at inc ⊢;grind
  exact cut T a.mem (wedge_ray a.mark sf sg)

end Forced
