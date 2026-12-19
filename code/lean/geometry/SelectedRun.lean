import FindJoint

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

theorem long_span (bs : List Bool) : wide (bs.map big) = 16*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,wide_cons,ih,List.length_cons,show (big b).width=16 by rfl]
    omega

theorem node_line (i : Nat) : linePoint R (16*i) = X R i 0 := by
  have step := (F R).stepB
  change ((16:Nat):R)*(F R).db=1 at step
  simp only [linePoint,X,Semiring.natCast_zero,Semiring.natCast_mul,Prod.mk.injEq];grind

theorem big_prefix (bs : List Bool) (lt : i < bs.length) :
    ∃ l : List Bool, ∃ b r, bs=l++b::r ∧ l.length=i := by
  induction bs generalizing i with
  | nil => simp at lt
  | cons b bs ih =>
    cases i with
    | zero => exact ⟨[],b,bs,rfl,rfl⟩
    | succ i =>
      obtain ⟨l,c,r,e,h⟩ := ih (i:=i) (by simpa using lt)
      exact ⟨b::l,c,r,by simp [e],by simp [h]⟩

theorem Reading.longs (d : Reading L K p₀ (v₀.map big ++ r₀)) (lt : i < v₀.length) :
    ∃ T ∈ L, Full T (X R i 0) horizontal 1 := by
  obtain ⟨l,b,r,e,h⟩ := big_prefix _ lt
  obtain ⟨T,ltT,t,w,f,g,c,u,len,_⟩ := d.edges (l.map big) (.big b) (r.map big ++ r₀)
    (by simp [e])
  rw [long_span,h,node_line] at u
  change 16*t=((16:Nat):R) at len
  have : t=1 := by grind
  subst t;exact ⟨T,ltT,u.full⟩

theorem Reading.far (d : Reading L K p₀ (v₀.map big ++ r₀)) (st : Stop r₀)
    (len : wide p₀ + wide (v₀.map big ++ r₀) = 141) :
    Stopped L v₀.length K := by
  cases r₀ with
  | nil =>
    rw [List.append_nil,long_span] at len
    have e := congrArg (fun x : Nat => (x:R)) len
    simp only [Semiring.natCast_add,Semiring.natCast_mul] at e
    have t := d.tiles.base
    left;grind
  | cons m r =>
    cases m with
    | left b =>
      obtain ⟨T,lt,t,w,f,g,h,u,_,opp⟩ := d.edges (v₀.map big) (.left b) r rfl
      rw [long_span,node_line] at u opp
      change distance2 _ _ _ = ((256:Nat):R) at opp
      exact .inr ⟨T,lt,t,w,f,g,h,u,by grind⟩
    | right | big => exact False.elim st

theorem oriented_ends (a : Atlas R xs) (e : xs=mirror p₀++q₀ ∨ xs=mirror q₀++p₀)
    (eq : q₀=v₀.map big ++ r₀) : EndOK p₀ ∧ EndOK r₀ ∧ wide p₀+wide q₀=141 := by
  have b : Atlas R (mirror p₀++q₀) := by
    rcases e with e|e
    · rw [← e];exact a
    have b := a.reversed
    rw [e,mirror_append,rev_mirror] at b;exact b
  have h := b.prefix (l:=mirror p₀) (r₀:=q₀) rfl
  have left : EndOK p₀ := by
    rcases h with z|u
    · have := congrArg mirror z;rw [rev_mirror] at this;exact .inl this
    rw [units_mirror] at u;exact .inr u
  have right := b.suffix (l:=mirror p₀ ++ v₀.map big) (r₀:=r₀) (by rw [eq,List.append_assoc])
  exact ⟨left,right,by rw [← wide_mirror p₀,← wide_append,b.1]⟩

end Forced
