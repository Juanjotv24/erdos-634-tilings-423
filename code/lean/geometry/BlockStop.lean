import BlockBank

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t : R} {i j r n s : Nat}

variable {K : R}

/-- At the left end of a gamma-starting base tile the opposite
    edge has squared length 256. Compute a point of its sloping
    side that would be strictly inside the last inverse tile. -/
theorem obtuse (a : AtSide tileSize T p horizontal t w f g h)
    (gamma : distance2 tileSize (move p horizontal t) w = 256) :
    t ≤ 1 ∧ 16*(t*(w.1-p.1)) = -15 ∧ t*(w.2-p.2) = 1 := by
  let X := w.1-p.1
  let Y := w.2-p.2
  have gt := a.full.pos
  let u := distance2 tileSize p w
  let v := distance2 tileSize (move p horizontal t) w
  obtain ⟨det1,prod,sz⟩ := h_data a
  change t*Y=1 at det1
  change 256*sq t + u - v = 512*t*X+465*t*Y at prod
  unfold Pair at sz
  have e : v = 256 := gamma
  have pair : 256*sq t + u = 241 ∧ 256*sq t ≤ 225 := by
    unfold u v at *
    grind
  have le : t ≤ 1 := by
    by_cases small : t ≤ 1
    · exact small
    have := OrderedRing.mul_pos (show 0 < t-1 by grind) (show 0 < t+1 by grind)
    unfold sq at pair;grind
  exact ⟨le,by change 16*(t*X) = -15;grind,det1⟩

theorem no_inverse (scene : Scene L K) (lt : T ∈ L)
    (a : AtSide tileSize T p horizontal t w f g h)
    (gamma : distance2 tileSize (move p horizontal t) w = 256) :
    inverse (p.1-1) p.2 ∉ L := by
  intro inv
  obtain ⟨le,x,y⟩ := obtuse a gamma
  let d := (F R).db
  have dd : 16*d=1 := by
    have step := (F R).stepB
    change ((16:Nat):R)*d = 1 at step
    grind
  let z : Point R := (p.1+d*(t*(w.1-p.1)),p.2+d*(t*(w.2-p.2)))
  have inside : Inside (inverse (p.1-1) p.2) z := by
    have dx : 16*(d*(t*(w.1-p.1))) = -15*d := by grind
    simp only [Inside,inverse,List.forall_mem_cons,val,z,y]
    grind
  have closed : Closed T z := by
    have pos := a.full.pos
    have pd : 0 < d := by grind
    have mul := OrderedRing.mul_pos pd pos
    have := OrderedRing.mul_nonneg (Std.le_of_lt pd) (show 0 ≤ 1-t by grind)
    have dt : 0 < 1-d*t := by grind
    intro l hl
    have one := OrderedRing.mul_nonneg (Std.le_of_lt dt) (a.full.left l hl)
    have two := OrderedRing.mul_nonneg (Std.le_of_lt mul) (a.marked.cycle.cycle.closed_second l hl)
    simp only [z,val] at one two ⊢
    grind
  have eq := touch scene.pack lt inv (scene.shape _ lt) closed inside
  have out := a.full.right
  rw [eq] at out
  have := a.full.pos
  simp only [Closed,inverse,List.forall_mem_cons,val,move,horizontal] at out
  grind

/-- The selected run either ends on the right leg or is stopped by
    the obtuse corner of the following base tile. -/
def Stopped (L : List (Tile R)) (n : Nat) (K : R) :=
  (n:R) = K ∨ ∃ T ∈ L, ∃ t w f g h,
    AtSide tileSize T (X R n 0) horizontal t w f g h ∧
    distance2 tileSize (move (X R n 0) horizontal t) w = 256

theorem stop_proved (scene : Scene L K) (pos : 1 ≤ n) (stop : Stopped L n K) :
    inverse ((n-1:Nat):R) 0 ∉ L := by
  have cast : ((n-1:Nat):R)+1 = (n:R) := by
    rw [← Semiring.natCast_succ,show n-1+1=n by omega]
  rcases stop with endpt | ⟨T,lt,t,w,f,g,h,a,opp⟩
  · intro inv
    have upper := (scene.bounds _ inv ((n:R),1) (by
      simp only [Closed,inverse,List.forall_mem_cons,val];grind)).2
    have := OrderedRing.zero_lt_one (R:=R)
    grind
  have bad := no_inverse scene lt a opp
  simp only [X,Semiring.natCast_zero,show (n:R)-1=((n-1:Nat):R) by grind] at bad
  exact bad

end Forced
