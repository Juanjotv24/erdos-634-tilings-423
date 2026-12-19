import FanContact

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

theorem FanTile.advance {t : R} (a : FanTile d L z s T f g h w)
    (tiles : Dissection d L k) (x : 0 < w.1) (eq : w.2 = t*w.1) : Ready L t := by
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
  obtain ⟨u,ok⟩ := (tiles.shape T a.mem).solid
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
  have le := a.le
  exact ⟨by grind,.inr ⟨T,a.mem,w.1,u.1,b,x,bp,a.mark.cycle.closed_second,
    by rw [pw];exact a.mark.cycle.cycle.closed_second,by rw [eu]; exact ok,
    g,(a.mark.faces g).mpr (by simp),zero,flat⟩⟩

theorem axis_full (shape : Shape d T) {b : R} (x : 0 < s) (y : 0 < b)
    (m : Marked T f g h (0,b) (s,0) (O R)) :
    Full T (0,0) horizontal s := by
  have lf := (m.faces f).mpr (by simp)
  have lh := (m.faces h).mpr (by simp)
  have z := m.third.2.1
  have qz := m.second.2.2
  have flat : slope f horizontal = 0 := by
    apply zero_right x
    simp only [val,horizontal,slope,O] at z qz ⊢;grind
  have rise : 0 < slope f up := by
    apply positive_factor y
    have gt := m.first.1
    simp only [val,up,slope,O] at z gt ⊢;grind
  have neg : slope h horizontal < 0 := by
    have p : 0 < -(slope h horizontal) := by
      apply positive_factor x
      have gt := m.third.1
      have hz := m.second.2.1
      simp only [val,horizontal,slope,O] at hz gt ⊢;grind
    grind
  have e : move ((0,0):Point R) horizontal s = (s,0) := by
    simp only [move,horizontal,Prod.mk.injEq];grind
  exact ⟨x,m.cycle.closed_second,by rw [e];exact m.closed_second,
    ⟨f,lf,z,flat⟩,⟨h,lh,by rw [e]; exact m.second.2.1,neg⟩,
    above_line shape (.inl rfl) lf z flat rise⟩

end Seam
