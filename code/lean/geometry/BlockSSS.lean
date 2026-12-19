import BlockDirection

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t : R} {i j r n s : Nat}

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem values (R : Type) [Field R] :
    A R tileSize = 16 ∧ B R tileSize = 256 ∧ C R tileSize = 225 := by
  simp only [A,B,C,sq,tileSize,turn,fixed];grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem translated (p q : Point R) :
    distance2 tileSize p q =
    256*sq (q.1-p.1) + 225*sq (q.2-p.2) + 465*(q.1-p.1)*(q.2-p.2) := by
  obtain ⟨a,b,c⟩ := values R
  simp only [A,B,C,distance2] at *
  rw [a,b,c]
  grind

/-- Signed area and scalar projection for any horizontal placement. -/
theorem h_data (a : AtSide tileSize T p horizontal t w f g h) :
    t*(w.2-p.2) = 1 ∧
    256*sq t + distance2 tileSize p w - distance2 tileSize (move p horizontal t) w =
      512*t*(w.1-p.1)+465*t*(w.2-p.2) ∧
    ((256*sq t = 16 ∧ Pair (distance2 tileSize p w) (distance2 tileSize (move p horizontal t) w) 256 225) ∨
     (256*sq t = 256 ∧ Pair (distance2 tileSize p w) (distance2 tileSize (move p horizontal t) w) 225 16) ∨
     (256*sq t = 225 ∧ Pair (distance2 tileSize p w) (distance2 tileSize (move p horizontal t) w) 16 256)) := by
  let X := w.1-p.1
  let Y := w.2-p.2
  have gt := a.full.pos
  have high := a.higher
  have sz := a.sizes
  obtain ⟨aa,bb,cc⟩ := values R
  simp only [Sizes,Pair,aa,bb,cc] at sz
  let u := distance2 tileSize p w
  let v := distance2 tileSize (move p horizontal t) w
  have base : distance2 tileSize p (move p horizontal t) = 256*sq t := by
    rw [translated]
    simp only [move,horizontal,sq];grind
  rw [base] at sz
  have prod : 256*sq t + u - v = 512*t*X+465*t*Y := by
    unfold u v X Y
    rw [translated,translated]
    simp only [horizontal,move,sq];grind
  have area : 4*(256*sq t)*u - sq (256*sq t+u-v) = 14175 := by
    change (256*sq t = 16 ∧ Pair u v 256 225) ∨
      (256*sq t = 256 ∧ Pair u v 225 16) ∨ (256*sq t = 225 ∧ Pair u v 16 256) at sz
    rcases sz with ⟨e,⟨j,k⟩|⟨j,k⟩⟩|⟨e,⟨j,k⟩|⟨j,k⟩⟩|⟨e,⟨j,k⟩|⟨j,k⟩⟩ <;>
      rw [e,j,k] <;> unfold sq <;> grind
  have det1 : t*Y = 1 := by
    have link : 4*(256*sq t)*u - sq (256*sq t+u-v) = 14175*sq (t*Y) := by
      rw [prod]
      unfold u X Y
      rw [translated];unfold sq; grind
    have eq := zero_right (show (0:R) < 14175 by grind) (b:=sq (t*Y)-1) (by grind)
    exact sq_unique (OrderedRing.mul_pos gt high) (by grind) (by unfold sq at *;grind)
  exact ⟨det1,prod,sz⟩

theorem h_options (a : AtSide tileSize T p horizontal t w f g h)
    (bound : p.1 ≤ w.1) :
    w.1 = p.1 ∧ ((t = 1 ∧ w.2 = p.2+1) ∨ (16*t = 15 ∧ 15*(w.2-p.2) = 16)) := by
  let X := w.1-p.1
  let Y := w.2-p.2
  have gt := a.full.pos
  let u := distance2 tileSize p w
  let v := distance2 tileSize (move p horizontal t) w
  obtain ⟨det1,prod,sz⟩ := h_data a
  change t*Y=1 at det1
  change 256*sq t + u - v = 512*t*X+465*t*Y at prod
  unfold Pair at sz
  have nonneg := OrderedRing.mul_nonneg (Std.le_of_lt gt) (show 0 ≤ X by unfold X;grind)
  have result : t*X = 0 ∧ (256*sq t = 256 ∨ 256*sq t = 225) := by
    unfold u v at prod
    grind
  have zero := zero_right gt result.1
  unfold X at zero
  refine ⟨by grind,?_⟩
  rcases result.2 with good|swap
  · have one := sq_unique gt (y:=1) (by grind) (by unfold sq at *;grind)
    left
    rw [one] at det1
    unfold Y at det1
    grind
  · have eq := sq_unique (OrderedRing.mul_pos (show (0:R)<16 by grind) gt)
      (y:=15) (by grind) (by unfold sq at *;grind)
    right
    have e := congrArg (fun z => z*Y) eq
    unfold Y at *
    grind

theorem d_options (a : AtSide tileSize T p diagonal 1 w f g h)
    (bound : (move p diagonal 1).1 ≤ w.1) :
    w = (p.1,p.2+1) := by
  have sz := a.sizes
  obtain ⟨aa,bb,cc⟩ := values R
  have base : distance2 tileSize p (move p diagonal 1) = 16 := by
    rw [translated]
    simp only [move,diagonal,sq];grind
  simp only [Sizes,aa,bb,cc,base] at sz
  have len : Pair (distance2 tileSize p w) (distance2 tileSize (move p diagonal 1) w)
      225 256 := by unfold Pair at *;grind
  let X := p.1-w.1
  let Y := (w.1-p.1)+(w.2-p.2)
  have disc : 0 < gram (256:R) 16 225 := by unfold gram; grind
  have E : 16*sq X+225*sq Y+(16+225-256)*X*Y = distance2 tileSize p w := by
    rw [translated];unfold X Y sq;grind
  have H : 16*sq (X-1)+225*sq Y+(16+225-256)*(X-1)*Y =
      distance2 tileSize (move p diagonal 1) w := by
    rw [translated];unfold X Y sq;simp only [diagonal,move];grind
  obtain ⟨height,alt⟩ := horizontal_options (x:=X) (y:=Y) (by grind) disc
    (diagonal_height a) (by rw [E,H];exact len)
  cases w
  simp only [move,diagonal,Prod.mk.injEq,X,Y] at height alt bound ⊢
  grind

/-- The extra tile is pinned to all three vertices, including
    the nonintegral swapped endpoints. -/
def Exchange (L : List (Tile R)) (p : Point R) :=
  ∃ T ∈ L, ∃ t w f g h, AtSide tileSize T p horizontal t w f g h ∧
    16*t = 15 ∧ w.1 = p.1 ∧ 15*(w.2-p.2) = 16

theorem upper_choice (pack : Packing L) (sh : Shaped tileSize L)
    (norm : Canonical L) (gate : Gate L p horizontal)
    (lt : T ∈ L) (a : AtSide tileSize T p horizontal t w f g h) :
    (direct p.1 p.2 ∈ L ∧ t = 1) ∨ Exchange L p := by
  obtain ⟨x,⟨et,ey⟩|⟨et,ey⟩⟩ := h_options a (horizontal_bound a pack sh lt gate)
  · have m := a.marked
    rw [show w = (p.1,p.2+1) by cases w; simp only [Prod.mk.injEq] at *;grind,
      show move p horizontal t = (p.1+1,p.2) by
        simp only [move,horizontal,Prod.mk.injEq];rw [et];grind] at m
    exact .inl ⟨by rw [← norm.lower lt m];exact lt,et⟩
  · exact .inr ⟨T,lt,t,w,f,g,h,a,et,x,ey⟩

theorem lower_choice (pack : Packing L) (sh : Shaped tileSize L)
    (norm : Canonical L) (gate : Gate L (move p diagonal 1) back)
    (lt : T ∈ L) (a : AtSide tileSize T p diagonal 1 w f g h) :
    inverse (p.1-1) p.2 ∈ L := by
  have top := d_options a (diagonal_bound a pack sh lt gate)
  have m := a.marked
  have m' : Marked T f g h (p.1-1+1,p.2+1) (p.1-1,p.2+1) (p.1-1+1,p.2) := by
    rw [show p.1-1+1=p.1 by grind,← top,show (p.1-1,p.2+1)=move p diagonal 1 by
      simp only [move,diagonal,Prod.mk.injEq];grind]
    exact m
  rw [← norm.upper lt m'];exact lt

end Forced
