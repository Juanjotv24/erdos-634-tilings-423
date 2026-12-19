import GapWedge

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}

variable {t : R}

theorem diagonal_scale (F : Frame R d) (pt : 0 < t)
    {m : Nat} (len : distance2 d p (move p diagonal t) = sq (m:R)) :
    t = (m:R)*F.da := by
  rw [(step_distance _ _ _).1] at len
  exact recover_parameter pt F.stepA len

theorem a_corner (geo : Geometry R d) (a : AtSide d T p diagonal 1 w f g h)
    (len : distance2 d p w = C R d)
    (last : distance2 d (move p diagonal 1) w = B R d) :
    w = (p.1,p.2+1) := by
  have disc : 0 < gram (B R d) (A R d) (C R d) := by
    have := geo.area
    unfold gram at *
    grind
  have opt := horizontal_options (x := p.1-w.1) geo.pa disc (diagonal_height a)
    (.inl ⟨by apply Eq.trans _ len; simp only [distance2,A,B,C,sq]; grind,
      by apply Eq.trans _ last; simp only [distance2,move,diagonal,A,B,C,sq]; grind⟩)
  obtain ⟨hi,x⟩ := opt
  have eq : p.1-w.1 = 0 := by
    rcases x with yes|no
    · exact yes
    have H : A R d*sq (p.1-w.1) + C R d +
        (A R d+C R d-B R d)*(p.1-w.1) = C R d := by
      have e : A R d*sq (p.1-w.1) + C R d*sq ((w.1-p.1)+(w.2-p.2)) +
          (A R d+C R d-B R d)*(p.1-w.1)*((w.1-p.1)+(w.2-p.2)) = C R d := by
        apply Eq.trans _ len;simp only [distance2,A,B,C,sq];grind
      rw [hi] at e
      unfold sq at *
      grind
    apply zero_right geo.pa
    have mult := congrArg (fun z => z*(p.1-w.1)) no
    simp only [sq] at H
    grind
  cases w
  simp only [Prod.mk.injEq]
  grind

/-- The only alternative still requiring an angular argument:
    an alpha corner with b on the diagonal and c on the other ray. -/
def AlphaStart (d : Lengths) (L : List (Tile R)) (p : Point R) : Prop :=
  ∃ T ∈ L, ∃ t w f g h, AtSide d T p diagonal t w f g h ∧
    distance2 d p (move p diagonal t) = B R d ∧
    distance2 d p w = C R d ∧ distance2 d (move p diagonal t) w = A R d

theorem gap_cases (geo : Geometry R d) (tiles : Dissection d L k)
    (norm : Canonical L) {r n i : Nat}
    (row : (diagram F L k).row r n) (pos : 0 < i) (lt : i < n) :
    ((diagram F L k).ordinary r i ∨ (diagram F L k).reversed r i) ∨
    AlphaStart d L ((i:R),(r:R)) := by
  obtain ⟨T,ltT,t,w,f,g,h,a⟩ := gap_side tiles row pos lt
  have right := row.2.1 i lt
  have acute := acute_gap geo a (wedge_bound tiles.pack ltT right a)
  have obt := geo.obtuse
  let p : Point R := ((i:R),(r:R))
  rcases a.sizes with ⟨base,rest⟩|⟨base,rest⟩|⟨base,_⟩
  · have eq := diagonal_scale (m:=d.a) (p:=p) F a.full.pos base
    rw [F.stepA] at eq
    subst t
    rcases rest with ⟨_,_⟩|⟨len,last⟩
    · grind
    have top := a_corner geo a len last
    have eq : ((i-1:Nat):R)+1 = (i:R) := by
      rw [← Semiring.natCast_succ,show i-1+1 = i by omega]
    have m := a.marked
    rw [top] at m
    have mq : Marked T f g h (((i-1:Nat):R)+1,(r:R)+1)
        (((i-1:Nat):R),(r:R)+1) (((i-1:Nat):R)+1,(r:R)) := by
      rw [eq,show (((i-1:Nat):R),(r:R)+1) = move p diagonal 1 by
        simp only [move,p,diagonal,Prod.mk.injEq];grind]
      exact m
    exact .inl (.inl (by change inverse ((i-1:Nat):R) (r:R) ∈ L;rw [← norm.upper ltT mq];exact ltT))
  · rcases rest with ⟨len,last⟩|⟨_,_⟩
    · exact .inr ⟨T,ltT,t,w,f,g,h,a,base,len,last⟩
    · grind
  · have eq := diagonal_scale (m:=d.c) (p:=p) F a.full.pos base
    refine .inl (.inr ⟨by have := row.1; omega,T,ltT,?_⟩)
    have z : point (along F r i) 0 = p := by
      simp only [point,move,along,p,dist,Semiring.natCast_zero,Prod.mk.injEq];grind
    rw [z]
    have full := a.full
    rw [eq] at full
    exact full

end Seam
