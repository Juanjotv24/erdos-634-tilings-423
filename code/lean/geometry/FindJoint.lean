import BaseTape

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

def Can (xs : List Letter) := Stop xs ∨ ∃ bs : List Bool, ∃ tail,
  xs = .big true :: (bs.map big ++ tail) ∧ Stop tail

theorem chunk (xs : List Letter) :
    ∃ bs : List Bool, ∃ t, xs=bs.map big ++ t ∧ (Stop t ∨ ∃ b r, t=.right b::r) := by
  induction xs with
  | nil => exact ⟨[],[],rfl,.inl True.intro⟩
  | cons x xs ih =>
    cases x with
    | left b => exact ⟨[],_,rfl,.inl True.intro⟩
    | right b => exact ⟨[],_,rfl,.inr ⟨b,xs,rfl⟩⟩
    | big b =>
      obtain ⟨bs,t,e,st⟩ := ih
      exact ⟨b::bs,t,by simp [e],st⟩

theorem mirror_step (l : List Letter) (b : Bool) :
    mirror (l++[big b])=big (!b)::mirror l := by rw [mirror_append];rfl

/-- Move a beta-starting long side across the cut until both
    outward readings either start with alpha or are stopped. -/
theorem slide (bs : List Bool) (x : List Letter) (hist : List Bool) (left : Stop p₀)
    (e : mirror l=hist.map big ++ p₀) (ok : Can (mirror l)) (right : Stop r₀)
    (eq : x=l++(bs.map big ++ r₀)) :
    ∃ p q, x=p++q ∧ Can (mirror p) ∧ Can q := by
  induction bs generalizing l hist with
  | nil => exact ⟨l,r₀,eq,ok,.inl right⟩
  | cons b bs ih =>
    cases b with
    | true => exact ⟨l,_,eq,ok,.inr ⟨bs,r₀,rfl,right⟩⟩
    | false =>
      apply ih (l:=l++[big false]) (hist:=true::hist)
      · rw [mirror_step,e];rfl
      · exact .inr ⟨hist,p₀,by rw [mirror_step,e];rfl,left⟩
      simp [eq]

theorem seek {l : List Letter} (q : List Letter) (eq : xs=l++q) (stop : Stop (mirror l)) :
    ∃ p r, xs=p++r ∧ Can (mirror p) ∧ Can r := by
  obtain ⟨bs,t,cut,st|⟨b,r,h⟩⟩ := chunk q
  · rw [cut] at eq
    exact slide bs xs [] stop rfl (.inl stop) st eq
  · subst t
    let l' := l ++ bs.map big ++ [Letter.right b]
    have eq' : xs=l'++r := by simp [l',eq,cut]
    have ss : Stop (mirror l') := by unfold l';rw [mirror_append];exact True.intro
    exact seek (l:=l') r eq' ss
termination_by q.length
decreasing_by simp [cut];omega

/-- The selected direction is not an input. -/
def Chosen (L : List (Tile R)) (K : R) (p q : List Letter) :=
  Reading L K p q ∧ NoFifteen L ∧ ∃ bs : List Bool, ∃ tail,
    q = .big true :: (bs.map big ++ tail) ∧ Stop tail

theorem choose_here {M : List (Tile R)} {J : R}
    (d : Reading L K p₀ q₀) (back : Reading M J q₀ p₀)
    (mir : Mirrors L M) (able : Can q₀) (free : ¬ Stop q₀) (other : Can p₀) :
    Chosen L K p₀ q₀ ∨ Chosen M J q₀ p₀ := by
  obtain ⟨bs,r,eq,st⟩ := able.resolve_left free
  subst q₀
  have ne : p₀≠[] := by intro e;subst p₀;exact d.atStart
  have pos := cast_less (R:=R) (wide_pos p₀ ne)
  rw [Semiring.natCast_zero] at pos
  have pk : 0 < K := by
    obtain ⟨T,lt,w,_,_,_,u,_⟩ := d.alpha
    have := (d.tiles.inside T lt _ u.full.right).2.1
    simp only [move,horizontal] at this;grind
  rcases other with s|⟨l,t,ep,z⟩
  · have g := (back.stop_cases s).resolve_left ne
    exact .inl ⟨d,stopped_choice d.tiles back.tiles pos pk mir g,bs,r,rfl,st⟩
  rcases joint_choice d.tiles back.tiles pos pk mir with a|b
  · exact .inl ⟨d,a,bs,r,rfl,st⟩
  exact .inr ⟨back,b,l,t,ep,z⟩

theorem select_cut (size : wide xs=141) (P : List (Tile R) → Prop)
    (charts : ∀ l r, xs=l++r → ∃ j : Joint R (mirror l) r, P j.fwd ∧ P j.bwd) :
    ∃ p q, ∃ L : List (Tile R), ∃ K, (xs=mirror p++q ∨ xs=mirror q++p) ∧ P L ∧ Chosen L K p q := by
  obtain ⟨l,r,e,left,right⟩ := seek (xs:=xs) xs (l:=[]) rfl True.intro
  obtain ⟨j,hf,hb⟩ := charts l r e
  have ok : Chosen j.fwd j.k (mirror l) r ∨ Chosen j.bwd j.j r (mirror l) := by
    by_cases stop : Stop r
    · have h : ¬ Stop (mirror l) := fun s => j.clean s stop
        (by rw [wide_mirror,← wide_append,← e,size])
      exact (choose_here j.backward j.forward j.mirrorB left h right).symm
    exact choose_here j.forward j.backward j.mirrorF right stop left
  rcases ok with f|b
  · exact ⟨_,_,_,_,.inl (by rw [rev_mirror,e]),hf,f⟩
  exact ⟨_,_,_,_,.inr (by rw [rev_mirror,e]),hb,b⟩

end Forced
