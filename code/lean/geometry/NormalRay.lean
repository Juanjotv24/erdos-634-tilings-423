import Peel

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

variable {s : R}

def normalRay (R : Type) [Field R] (d : Lengths) : Point R :=
  (-(B R d+C R d-A R d), 2*B R d)

def projection (d : Lengths) (p w : Point R) :=
  2*B R d*(w.1-p.1)+(B R d+C R d-A R d)*(w.2-p.2)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem projected (d : Lengths) (p w : Point R) (s : R) :
    let q := move p horizontal s
    distance2 d p q + distance2 d p w - distance2 d q w = s*projection d p w ∧
    distance2 d p q + distance2 d q w - distance2 d p w = -s*projection d q w := by
  simp only [distance2,move,horizontal,B,C,A,sq,projection]
  grind

theorem sloping_face (d : Lengths) (height : 0 < w.2-p.2)
    (z : val g p = 0) (zw : val g w = 0)
    (opp : 0 < -(slope g horizontal)*projection d p w) :
    0 < slope g (normalRay R d) := by
  have eq : slope g (normalRay R d)*(w.2-p.2) =
      -(slope g horizontal)*projection d p w := by
    have e : g.x*(w.1-p.1)+g.y*(w.2-p.2) = 0 := by unfold val at z zw; grind
    have m := congrArg (fun t => 2*B R d*t) e
    simp only [slope,horizontal,normalRay,projection] at *
    grind
  exact positive_factor height (eq.symm ▸ opp : 0 < slope g (normalRay R d)*(w.2-p.2))

theorem face_ray (pb : 0 < B R d) (flat : slope f horizontal = 0)
    (rise : 0 < slope f up) : 0 < slope f (normalRay R d) := by
  simp only [horizontal,up,normalRay,slope] at *
  have eq : f.x = 0 := by grind
  rw [eq]
  have := OrderedRing.mul_pos (show 0 < f.y by grind) pb
  grind

theorem wedge_ray (m : Marked T f g h w q p)
    (sf : 0 < slope f v) (sg : 0 < slope g v) :
    Soon fun t => Inside T (move p v t) := by
  apply eventually_all T (fun l t => 0 < val l (move p v t))
  intro l hl
  simp only [travel]
  rcases (m.faces l).mp hl with rfl|rfl|rfl
  · rw [m.third.2.1]
    exact ⟨1, OrderedRing.zero_lt_one, fun _ hs _ => by
      have := OrderedRing.mul_pos sf hs;grind⟩
  · rw [m.third.2.2]
    exact ⟨1, OrderedRing.zero_lt_one, fun _ hs _ => by
      have := OrderedRing.mul_pos sg hs;grind⟩
  · exact affine_pos _ m.third.1

def Enters (d : Lengths) (T : Tile R) (p : Point R) :=
  Soon fun t => Inside T (move p (normalRay R d) t)

theorem one_end (pb : 0 < B R d) (obt : A R d + C R d < B R d)
    (a : AtSide d T p horizontal s w f g h)
    (side : distance2 d p (move p horizontal s) ≠ B R d) :
    Enters d T p ∨ Enters d T (move p horizontal s) := by
  have alt : distance2 d p (move p horizontal s) + distance2 d p w <
      distance2 d (move p horizontal s) w ∨
      distance2 d p (move p horizontal s) + distance2 d (move p horizontal s) w <
      distance2 d p w := by
    have sz := a.sizes
    simp only [Sizes,Pair] at sz
    grind
  have sf := face_ray pb a.flat a.rise
  have proj := projected d p w s
  have height := a.higher
  rcases alt with first|last
  · have neg : 0 < -projection d p w := positive_factor a.full.pos (by grind)
    exact .inl (wedge_ray a.marked sf
      (sloping_face d height a.marked.third.2.2 a.marked.first.2.1 (by
        have := OrderedRing.mul_pos a.inc neg;grind)))
  · have pos : 0 < projection d (move p horizontal s) w :=
      positive_factor a.full.pos (by grind)
    have ht : 0 < w.2-(move p horizontal s).2 := by simp only [move,horizontal];grind
    exact .inr (wedge_ray a.marked.flip sf
      (sloping_face d ht a.marked.second.2.1 a.marked.first.2.2
        (OrderedRing.mul_pos (by have := a.neg;grind) pos)))

end Seam
