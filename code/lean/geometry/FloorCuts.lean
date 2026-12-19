import ReadLengths

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}

structure Ground (L : List (Tile R)) : Prop where
  shape : Shaped tileSize L
  pack : Packing L
  high : ∀ T ∈ L, ∀ p, Closed T p → 0 ≤ p.2

def GapFree (L : List (Tile R)) (x y : R) :=
  ∀ s, x ≤ s → s ≤ y → ∃ T ∈ L, Closed T (s,0)

def BreakAt (L : List (Tile R)) (x : R) := ¬ Through L (x,0) horizontal

theorem positive_height (a : Ground L) (lt : T ∈ L) (i : Inside T p) :
    0 < p.2 := by
  obtain ⟨s,hs,tiny⟩ := (i.tiny down).sample
  have b := a.high T lt _ (fun l hl => Std.le_of_lt (tiny l hl))
  simp only [move,down] at b;grind

theorem vertex_break (a : Ground L) (lt : T ∈ L) (m : Marked T f g h (x,0) q w) :
    BreakAt L x := by
  rintro ⟨V,lv,c,_⟩
  obtain ⟨r,ir⟩ := (a.shape T lt).solid
  have high := positive_height a lt ir
  have near : Soon fun t => Inside V (blend (x,0) r t) := by
    apply eventually_all V (fun l t => 0 < val l (blend (x,0) r t))
    intro l hl
    rcases c.face l hl with pos|⟨zero,flat,rise⟩
    · apply (affine_pos (val l r - val l (x,0)) pos).mono
      intro t e;rw [blend_val];grind
    · have hp : 0 < val l r := by
        simp only [slope,horizontal,up,val] at zero flat rise ⊢
        have := OrderedRing.mul_pos (show 0 < l.y by grind) high
        grind
      refine ⟨1,by grind,fun t ht _ => ?_⟩
      dsimp only;rw [blend_val,zero];have := OrderedRing.mul_pos ht hp;grind
  have small : Soon fun s : R => s < 1 := ⟨1,by grind,fun _ _ h => h⟩
  obtain ⟨s,hs,inn,sm⟩ := (near.both small).sample
  have eq := touch a.pack lt lv (a.shape T lt)
    (closed_blend m.cycle.cycle.closed_second (fun l hl => Std.le_of_lt (ir l hl)) hs sm) inn
  subst V
  have flat (l : Face R) (hl : l ∈ T) (z : val l (x,0) = 0) : l.x=0 ∧ 0 < l.y := by
    have := c.face l hl
    simp only [slope,horizontal,up] at this;grind
  obtain ⟨gx,gy⟩ := flat g ((m.faces g).mpr (by simp)) m.first.2.1
  obtain ⟨hx,hy⟩ := flat h ((m.faces h).mpr (by simp)) m.first.2.2
  have z := m.first.2
  have b := m.second
  simp only [val,gx,hx] at z b
  have := zero_right hy (b:=q.2) (by grind)
  rw [this] at b
  grind

theorem ground_start (a : Ground L) (cover : GapFree L x y) (lt : x < y)
    (cut : BreakAt L x) :
    ∃ T ∈ L, ∃ t m, Full T (x,0) horizontal t ∧ 16*t=((m : Letter).width:R) := by
  have often : Often fun s => ∃ T ∈ L, Closed T (move (x,0) horizontal s) := by
    have sm : Soon fun s : R => 0 < s ∧ s < y-x := ⟨y-x,by grind,fun _ p h => ⟨p,h⟩⟩
    apply sm.often.mono
    intro s hs
    obtain ⟨T,ltT,cl⟩ := cover (x+s) (by grind) (by grind)
    rw [show move (x,0) horizontal s = (x+s,0) by simp only [move,horizontal,Prod.mk.injEq];grind]
    exact ⟨T,ltT,cl⟩
  obtain ⟨T,ltT,h⟩ := one_recurs L (fun T s => Closed T (move (x,0) horizontal s)) often
  have front (f : Face R) (hf : f ∈ T) :
      0 < val f (x,0) ∨ (val f (x,0)=0 ∧ 0 ≤ slope f horizontal) := by
    have b : Often fun s => 0 ≤ val f (x,0)+slope f horizontal*s :=
      h.mono fun s c => by rw [← travel];exact c f hf
    have := limit b
    obtain ⟨s,hs,_,ok⟩ := b 1 (by grind)
    by_cases neg : slope f horizontal < 0
    · have := OrderedRing.mul_pos (show 0 < -(slope f horizontal) by grind) hs
      grind
    grind
  have rim : Rim T (x,0) horizontal := by
    refine ⟨?_,front,?_⟩
    · apply Classical.byContradiction
      intro bad
      have inside : Soon fun s => Inside T (move (x,0) horizontal s) := by
        apply eventually_all T (fun f s => 0 < val f (move (x,0) horizontal s))
        intro f hf
        simp only [travel]
        rcases front f hf with pos|⟨z,ge⟩
        · exact affine_pos _ pos
        have ne : slope f horizontal ≠ 0 := fun eq => bad ⟨f,hf,z,eq⟩
        refine ⟨1,by grind,fun s hs _ => ?_⟩
        have := OrderedRing.mul_pos (show 0 < slope f horizontal by grind) hs
        grind
      obtain ⟨s,_,inn⟩ := inside.sample
      have := positive_height a ltT inn
      simp only [move,horizontal] at this;grind
    obtain ⟨v,i⟩ := (a.shape T ltT).solid
    refine ⟨v.1-x,v.2,positive_height a ltT i,?_⟩
    rw [show move (move (x,0) horizontal (v.1-x)) up v.2 = v by
      cases v;simp only [move,horizontal,up,Prod.mk.injEq];grind]
    exact fun l hl => Std.le_of_lt (i l hl)
  have reg : Regular L horizontal :=
    fun U lu => (a.shape U lu).regular_one (.inl rfl) U (by simp)
  obtain ⟨t,w,f,g,h,u⟩ := at_start (a.shape T ltT) (.inl rfl) (rim.endpoint reg ltT cut)
  obtain ⟨m,len,_⟩ := read_length u
  exact ⟨T,ltT,t,m,u.full,len⟩


def SpanOK (x y : R) := ∃ n : Int, (n:R)=16*(y-x) ∧ LengthSum n

theorem measure (a : Ground L) (fuel : Nat) (cover : GapFree L x y)
    (le : x ≤ y) (bound : 16*(y-x) ≤ (fuel:R))
    (start : BreakAt L x) (stop : BreakAt L y) : SpanOK x y := by
  induction fuel generalizing x with
  | zero =>
    have e : y=x := by grind
    exact ⟨0,by grind,0,0,0,by decide⟩
  | succ n ih =>
    by_cases eq : y=x
    · exact ⟨0,by grind,0,0,0,by decide⟩
    obtain ⟨T,lt,t,m,full,len⟩ := ground_start a cover (by grind) start
    have pos := full.pos
    have next : x+t ≤ y := by
      apply Classical.byContradiction
      intro bad
      have issue := full.middle lt (t:=y-x) (by grind) (by grind)
      rw [show move (x,0) horizontal (y-x) = (y,0) by
        simp only [move,horizontal,Prod.mk.injEq];grind] at issue
      exact stop issue
    have cut := full.terminal a.pack lt
    rw [show move (x,0) horizontal t = (x+t,0) by
        simp only [move,horizontal,Prod.mk.injEq];grind] at cut
    have one : (1:R) ≤ (m.width:R) := by
      by_cases e : m.width=1
      · rw [e];grind
      have := cast_less (R:=R) (show 1<m.width by have := m.width_pos;omega)
      grind
    obtain ⟨k,kv,i,j,l,eqk⟩ := ih (x:=x+t) (fun s lo hi => cover s (by grind) hi)
      next (by grind) cut
    refine ⟨k+(m.width:Int),?_,i+m.four,j+m.shortB,l,?_⟩
    · rw [Ring.intCast_add,Ring.intCast_natCast];grind
    unfold Letter.width;omega


end Trace423
