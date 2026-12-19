import BlockRoof

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t : R} {i j r n s : Nat}

/-- A word of actual edges on the opposite side of the vertical seam.
    Lengths on this side are measured in units of 1/15 of F. -/
def OnLeft (L : List (Tile R)) (word : List Edge) :=
  ∀ l e r, word = l ++ e :: r →
    ∃ U ∈ L, (∀ q, Closed U q → q.1 ≤ 0) ∧
      ∀ y : R, (span fixed l : R) < 15*y →
        15*y < ((span fixed l + length fixed e : Nat) : R) → Closed U (0,y)

/-- Boundary data only. No crossing or new tile is assumed. -/
def LeftBank (L : List (Tile R)) (n : Nat) :=
  ∀ w, w ≤ n → GridH L w → 1 ≤ w → w ≤ 3 →
    ∃ x xs, x ≠ Edge.b ∧ 15*w ≤ span fixed (x::xs) ∧ OnLeft L (x::xs)

theorem OnLeft.pass {word : List Edge} (bank : OnLeft L word)
    (cross : Crosses fixed word (15*s)) : LeftPass L (X R 0 s) := by
  obtain ⟨l,e,r,eq,lo,hi⟩ := cross
  obtain ⟨U,lu,left,seg⟩ := bank l e r eq
  have a := cast_less (R:=R) lo
  have b := cast_less (R:=R) hi
  have eq15 : ((15*s:Nat):R) = 15*(s:R) := by rw [Semiring.natCast_mul];grind
  rw [eq15] at a b
  let d := ((span fixed l + length fixed e : Nat) : R) - 15*(s:R)
  have pd : 0 < d := by unfold d;grind
  refine ⟨U,lu,?_,by simpa only [X,Semiring.natCast_zero] using left⟩
  refine ⟨d*(F R).db,OrderedRing.mul_pos pd ?_,?_⟩
  · have step := (F R).stepB
    change ((16:Nat):R)*(F R).db = 1 at step
    grind
  intro t pos small
  have step := (F R).stepB
  change ((16:Nat):R)*(F R).db = 1 at step
  have mult : 16*(d*(F R).db) = d := by grind
  unfold d at mult small
  rw [show move (X R 0 s) up t = (0,(s:R)+t) by
    simp only [X,move,up,Semiring.natCast_zero,Prod.mk.injEq];grind]
  exact seg _ (by grind) (by grind)

variable {K : R}

def H (L : List (Tile R)) (n w : Nat) := w ≤ n ∧ GridH L w
def Tr (L : List (Tile R)) (n s r i : Nat) := s ≤ n ∧ Trap L s r i

theorem rules (h : Scene L K) (run : Run L n) (pos : 1 ≤ n) (banks : LeftBank L n) :
    Block.Rules n (H L n) (Tr L n) := by
  constructor
  · refine ⟨pos,?_,?_⟩
    · intro i j _ sum
      rw [show i=0 by omega,show j=0 by omega,Semiring.natCast_zero];exact run.first
    · intro i j _ sum;omega
  · rintro w ⟨bound,grid⟩ lo hi
    obtain ⟨x,xs,nb,width,bank⟩ := banks w bound grid lo hi
    refine ⟨x,xs,nb,width,fun cross => ?_⟩
    have pass : LeftPass L (X R (w-w) w) := by rw [Nat.sub_self]; exact bank.pass cross
    obtain ⟨lt,step⟩ := extend h run grid lo (Nat.le_refl _) hi bound
      (pass.gate rfl) (w+1) (by omega) (fun _ => rfl) (fun _ => pass.gate rfl)
    refine ⟨lt,?_⟩
    rcases step with large|⟨j,hj,hk,next⟩
    · exact .inl ⟨lt,large⟩
    exact .inr ⟨j,hj,by omega,lt,next⟩
  · rintro s r i ⟨bound,tr⟩ lo hi inside
    obtain ⟨xs,width,start⟩ := roof h run tr bound lo inside
    refine ⟨xs,width,fun cross => ?_⟩
    obtain ⟨lt,step⟩ := extend h run tr.1 lo (by omega) hi bound (start cross)
      r (by omega) (by omega) (by omega)
    refine ⟨lt,?_⟩
    rcases step with large|⟨j,hj,hk,next⟩
    · exact .inl ⟨lt,large,tr.2⟩
    exact .inr ⟨j,hj,hk,lt,next⟩

end Forced
