import BothWays

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

open Letter
variable {p₀ q₀ l r₀ xs ys : List Letter} {b : Bool}
variable {v₀ : List Bool}
variable {d : R} {m : Letter}

theorem anchor_eq {x y : R} {i : Nat} (ex : 16*x=(i:R)+16*y) :
    x-y=(i:R)*(F R).db := by
  have := scale16 R
  grind

theorem anchor_nat (i : Nat) : 16*((i:R)*(F R).db)=(i:R) := by
  have := scale16 R;grind

theorem shift_display (a : Tiled L 0 K) (offset : 16*d=(s:R))
    (old : Displays L (s+i) m) : Displays ((baseShift d).chart L) i m := by
  obtain ⟨T,lt,t,w,f,g,h,u,len,opp⟩ := old
  have high := u.higher
  simp only [linePoint] at high
  refine (baseShift d).display a lt u.marked u.sizes u.full.pos (by grind) ?_ ?_ len opp
  all_goals
    have old := anchor_nat (R:=R) (s+i)
    have new := anchor_nat (R:=R) i
    rw [Semiring.natCast_add] at old
    simp only [baseShift,linePoint,move,horizontal,Prod.mk.injEq,Semiring.natCast_add];grind

theorem reverse_display (a : Tiled L 0 K) (offset : 16*d=((s+(m.width+i):Nat):R))
    (old : Displays L s m) : Displays ((baseReverse d).chart L) i m.rev := by
  obtain ⟨T,lt,t,w,f,g,h,u,len,opp⟩ := old
  have high := u.higher
  simp only [linePoint] at high
  have len' : 16*t=(m.rev.width:R) := by rw [show m.rev.width=m.width by cases m <;> rfl];exact len
  refine (baseReverse d).display a lt u.marked.flip (swap_sizes u.sizes) u.full.pos
    (by grind) ?_ ?_ len' (other_length u len opp)
  all_goals
    have old := anchor_nat (R:=R) s
    have new := anchor_nat (R:=R) i
    simp only [Semiring.natCast_add] at offset
    simp only [baseReverse,linePoint,move,horizontal,Prod.mk.injEq];grind

theorem forward_reading (a : Tiled L 0 K) (read : Reading L K [] (l++r₀))
    (offset : 16*d=(wide l:R)) : Reading ((baseShift d).chart L) (K-d) (mirror l) r₀ := by
  constructor
  · rw [wide_mirror,← offset];exact shift_tiled a d
  intro p m r e
  apply shift_display a offset
  rw [← wide_append]
  exact read.edges _ _ r (by rw [e,List.append_assoc])

theorem backward_reading (a : Tiled L 0 K) (read : Reading L K [] (l++r₀))
    (offset : 16*d=(wide l:R)) (size : wide (l++r₀)=141) :
    Reading ((baseReverse d).chart L) d r₀ (mirror l) := by
  constructor
  · rw [wide_append] at size
    have h := congrArg (fun x : Nat => (x:R)) size
    rw [Semiring.natCast_add] at h
    rw [show (wide r₀:R)=141-16*d by grind]
    exact reverse_tiled a d
  intro p m r e
  have split : l=mirror r ++ m.rev :: mirror p := by
    have t := congrArg mirror e
    rw [rev_mirror,mirror_append,show mirror (m::r)=mirror r ++ [m.rev] by simp [mirror]] at t
    simpa [List.append_assoc] using t
  have old := read.edges (mirror r) m.rev (mirror p ++ r₀) (by simp [split])
  have off : 16*d = ((wide (mirror r)+(m.rev.width+wide p):Nat):R) := by
    rw [offset,split,wide_append,wide_cons,wide_mirror p]
  have result := reverse_display a off old
  rw [show m.rev.rev=m by cases m <;> simp [Letter.rev]] at result
  exact result

end Forced
