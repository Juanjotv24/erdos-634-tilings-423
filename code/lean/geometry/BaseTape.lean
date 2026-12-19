import EndAngles

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

/-- Each edge specifies its length and which end carries gamma
    (or, on length 16, whether the starting end carries alpha). -/
inductive Letter where
  | left (fifteen : Bool)
  | right (fifteen : Bool)
  | big (alpha : Bool)
  deriving DecidableEq

namespace Letter
def rev : Letter → Letter
  | .left b => .right b
  | .right b => .left b
  | .big b => .big (!b)
def four : Letter → Nat
  | .left b | .right b => if b then 0 else 1
  | .big _ => 4
def shortB : Letter → Nat
  | .left b | .right b => b.toNat
  | .big _ => 0
def width (m : Letter) := 4*m.four + 15*m.shortB
def opposite : Letter → Nat
  | .left _ => 256
  | .right b | .big b => if b then 16 else 225
theorem width_pos (m : Letter) : 0 < m.width := by
  cases m with
  | left b | right b | big b => cases b <;> decide
end Letter

open Letter
variable {p₀ q₀ l r₀ xs ys : List Letter} {b : Bool}

def units (xs : List Letter) := (xs.map four).sum
def numB (xs : List Letter) := (xs.map shortB).sum
def wide (xs : List Letter) := 4*units xs + 15*numB xs
def mirror (xs : List Letter) := xs.reverse.map rev
def Stop : List Letter → Prop
  | [] => True
  | .left _ :: _ => True
  | _ => False

theorem wide_append (xs ys : List Letter) : wide (xs++ys) = wide xs + wide ys := by
  simp only [wide,units,numB,List.map_append,List.sum_append];omega

theorem wide_cons (x : Letter) (xs : List Letter) :
    wide (x::xs) = x.width + wide xs := by
  simp only [wide,units,numB,List.map_cons,List.sum_cons,width];omega

theorem wide_mirror (xs : List Letter) : wide (mirror xs)=wide xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show mirror (x::xs) = mirror xs ++ [rev x] by simp [mirror],
      wide_append,ih,wide_cons,wide_cons]
    have eq : (rev x).width=x.width := by cases x <;> rfl
    rw [eq,show wide []=0 by rfl];omega

theorem wide_pos (xs : List Letter) (ne : xs ≠ []) : 0 < wide xs := by
  cases xs with
  | nil => contradiction
  | cons x xs => rw [wide_cons];have := x.width_pos;omega

def linePoint (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] (d : Nat) : Point R := ((d:R)*(F R).db,0)

def Displays (L : List (Tile R)) (d : Nat) (m : Letter) :=
  ∃ T ∈ L, ∃ t w f g h, AtSide tileSize T (linePoint R d) horizontal t w f g h ∧
    16*t=(m.width:R) ∧
    distance2 tileSize (move (linePoint R d) horizontal t) w = (m.opposite:R)

/-- A chart at a base vertex, with all ensuing base sides read in order. -/
structure Reading (L : List (Tile R)) (K : R) (p q : List Letter) : Prop where
  tiles : Tiled L (wide p:R) K
  edges : ∀ l m r, q=l++m::r → Displays L (wide l) m

/-- Two descriptions of the very same joint. -/
structure Joint (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (p q : List Letter) where
  fwd : List (Tile R)
  bwd : List (Tile R)
  k : R
  j : R
  forward : Reading fwd k p q
  backward : Reading bwd j q p
  mirrorF : Mirrors fwd bwd
  mirrorB : Mirrors bwd fwd

def Atlas (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (xs : List Letter) :=
  wide xs=141 ∧ ∀ l r, xs=l++r → Nonempty (Joint R (mirror l) r)

theorem display_origin : linePoint R 0 = O R := by
  simp only [linePoint,O,Semiring.natCast_zero,Prod.mk.injEq];grind

theorem Reading.gamma (data : Reading L K p₀ (.left b :: xs)) : GammaStart L := by
  obtain ⟨T,lt,t,w,f,g,h,u,_,opp⟩ := data.edges [] _ _ rfl
  rw [show wide []=0 by rfl,display_origin] at u opp
  refine ⟨T,lt,t,w,f,g,h,u,?_⟩
  change distance2 _ _ _ = ((256:Nat):R) at opp
  grind

theorem Reading.alpha (data : Reading L K p₀ (.big true :: xs)) : AlphaStart L := by
  obtain ⟨T,lt,t,w,f,g,h,u,len,opp⟩ := data.edges [] _ _ rfl
  rw [show wide []=0 by rfl,display_origin] at u opp
  change 16*t=((16:Nat):R) at len
  change distance2 _ _ _ = ((16:Nat):R) at opp
  have eq : t=1 := by grind
  subst t
  exact ⟨T,lt,w,f,g,h,u,by change distance2 _ (move (O R) _ _) _ = _;grind⟩

theorem Reading.first {x : Letter} (data : Reading L K [] (x::xs)) : 0 < x.four := by
  have a : Tiled L 0 K := by
    have := data.tiles
    rw [show wide []=0 by rfl,Semiring.natCast_zero] at this;exact this
  cases x with
    | left b => exact False.elim (gamma_not_corner a data.gamma)
    | big b => change 0<4;decide
    | right b =>
      cases b with
      | false => decide
      | true =>
        obtain ⟨T,lt,t,w,f,g,h,u,len,opp⟩ := data.edges [] _ _ rfl
        rw [show wide []=0 by rfl,display_origin] at u opp
        change 16*t=((15:Nat):R) at len
        change distance2 _ _ _ = ((16:Nat):R) at opp
        exact False.elim (short_alpha_not_corner a lt u (by grind) (by grind))

theorem Reading.atStart (data : Reading L K [] (.big true :: xs)) : False := by
  have a := data.tiles
  rw [show wide []=0 by rfl,Semiring.natCast_zero] at a
  exact alpha_not_corner a data.alpha

theorem Reading.stop_cases (d : Reading L K p₀ q₀) (st : Stop q₀) :
    q₀=[] ∨ GammaStart L := by
  cases q₀ with
  | nil => exact .inl rfl
  | cons m xs =>
    cases m with
    | left => exact .inr d.gamma
    | right | big => exact False.elim st

theorem Joint.clean (a : Joint R p₀ q₀) (sp : Stop p₀) (sq : Stop q₀)
    (len : wide p₀+wide q₀=141) : False := by
  rcases a.forward.stop_cases sq with rfl|gr
  · have t := a.backward.tiles
    rw [show wide []=0 by rfl,Semiring.natCast_zero] at t
    rcases a.backward.stop_cases sp with rfl|gl
    · contradiction
    exact gamma_not_corner t gl
  rcases a.backward.stop_cases sp with rfl|gl
  · have t := a.forward.tiles
    rw [show wide []=0 by rfl,Semiring.natCast_zero] at t
    exact gamma_not_corner t gr
  exact no_double_gamma a.backward.tiles a.mirrorF gl gr

theorem rev_mirror (xs : List Letter) : mirror (mirror xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show mirror (x::xs) = mirror xs ++ [rev x] by simp [mirror],
      show mirror (mirror xs ++ [rev x])=rev (rev x)::mirror (mirror xs) by simp [mirror],ih]
    cases x <;> simp [rev]

theorem mirror_append (xs ys : List Letter) : mirror (xs++ys)=mirror ys ++ mirror xs := by
  simp [mirror]

theorem units_mirror (xs : List Letter) : units (mirror xs)=units xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show mirror (x::xs) = mirror xs ++ [rev x] by simp [mirror]]
    have eq : (rev x).four=x.four := by cases x <;> rfl
    simp only [units,List.map_append,List.map_cons,List.sum_append,List.sum_cons,eq,
      List.map_nil,List.sum_nil] at *
    omega

def EndOK (xs : List Letter) := xs=[] ∨ 0 < units xs

theorem Atlas.prefix (a : Atlas R xs) (eq : xs=l++r₀) : EndOK l := by
  cases l with
  | nil => exact .inl rfl
  | cons x l =>
    subst xs
    obtain ⟨j⟩ := a.2 [] _ rfl
    have one := Reading.first j.forward
    right;simp only [units,List.map_cons,List.sum_cons];omega

def Joint.flip (a : Joint R p₀ q₀) : Joint R q₀ p₀ :=
  ⟨a.bwd,a.fwd,a.j,a.k,a.backward,a.forward,a.mirrorB,a.mirrorF⟩

theorem Atlas.reversed (a : Atlas R xs) : Atlas R (mirror xs) := by
  refine ⟨by rw [wide_mirror,a.1],?_⟩
  intro l r e
  have E := congrArg mirror e
  rw [rev_mirror,mirror_append] at E
  obtain ⟨j⟩ := a.2 _ _ E
  rw [rev_mirror] at j
  exact ⟨j.flip⟩

theorem Atlas.suffix (a : Atlas R xs) (eq : xs=l++r₀) : EndOK r₀ := by
  have ok := a.reversed.prefix (show mirror xs=mirror r₀ ++ mirror l by rw [eq,mirror_append])
  rcases ok with e|h
  · have := congrArg mirror e
    rw [rev_mirror] at this;exact .inl this
  rw [units_mirror] at h;exact .inr h

end Forced
