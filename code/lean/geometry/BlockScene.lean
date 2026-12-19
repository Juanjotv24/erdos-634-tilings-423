import BlockSSS

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t : R} {i j r n s : Nat}

def X (R : Type) [Field R] (i j : Nat) : Point R := ((i:R),(j:R))

def Patch (L : List (Tile R)) (s r : Nat) :=
  (∀ i j : Nat, j < r → i+j < s → direct (i:R) (j:R) ∈ L) ∧
  (∀ i j : Nat, j < r → i+j+1 < s → inverse (i:R) (j:R) ∈ L)

def GridH (L : List (Tile R)) (s : Nat) := Patch L s s
def Trap (L : List (Tile R)) (s r i : Nat) :=
  Patch L s r ∧ Exchange L (X R i r)

/-- Only a wedge of the target is needed. Tiles may cross x = 0. -/
structure Scene (L : List (Tile R)) (K : R) : Prop where
  pack : Packing L
  shape : Shaped tileSize L
  norm : Canonical L
  bounds : ∀ T ∈ L, ∀ q, Closed T q → 0 ≤ q.2 ∧ q.1 + q.2 ≤ K
  cover : ∀ q, Delta K q → ∃ T ∈ L, Closed T q

variable {K : R}
theorem Scene.covered (h : Scene L K) (room : Room K p v) : Covered L p v := by
  obtain ⟨x,y,sum,dir⟩ := room
  have moveIn : Soon fun s =>
      0 ≤ (move p v s).1 ∧ 0 ≤ (move p v s).2 ∧
      (move p v s).1 + (move p v s).2 < K := by
    rcases dir with eq|⟨eq,pos⟩
    · subst v
      refine ⟨K-(p.1+p.2),by grind,fun s hs tiny => ?_⟩
      simp only [move,horizontal]
      grind
    · subst v
      refine ⟨p.1,pos,fun s hs tiny => ?_⟩
      simp only [move,diagonal]
      grind
  apply moveIn.mono
  intro s hs
  generalize move p v s = q at hs ⊢
  refine ⟨K-(q.1+q.2),by grind,fun t ht small => h.cover _ ?_⟩
  simp only [Delta,move,up]
  grind

theorem Scene.regular (h : Scene L K) (dir : v = horizontal ∨ v = diagonal) :
    Regular L v := by
  intro T lt f hf flat
  have := (h.shape T lt).normal f hf
  rcases dir with eq|eq <;> subst v <;>
    simp only [horizontal,diagonal,up,slope] at flat ⊢ <;> grind


def F (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] : Frame R tileSize :=
  calibrated R tileSize (by decide) (by decide)

theorem build_supply {d : Lengths} {A : Track R} {n : Nat}
    (tiling : Scene L K) (dir : A.dir = horizontal ∨ A.dir = diagonal)
    (metric : Metric L A d)
    (cells : ∀ i, i < n → Room K (point A i) A.dir ∧ Support L (point A i) A.dir) :
    Supply L A d n :=
  ⟨tiling.regular dir, fun i lt => tiling.covered (cells i lt).1,
   fun i lt => backed_of_support (cells i lt).2,fun i _ => metric i⟩


theorem slope_supply {d : Lengths} {F : Frame R d} {m : Nat} (tiling : Scene L K) (metric : Metric L (along F r m) d)
    (room : ((r+m:Nat):R) < K) (le : j ≤ m)
    (tiles : ∀ q : Nat, q < j → direct ((m-q-1:Nat):R) ((r+q:Nat):R) ∈ L) :
    Supply L (along F r m) d (j*d.a) := by
  apply build_supply tiling (.inr rfl) metric
  intro i lt
  obtain ⟨q,hq,t,lo,hi,eq⟩ := cell (along F r m) F.stepA lt
  have add : (m:R) = ((m-q-1:Nat):R) + (q:R) + 1 := by
    rw [← Semiring.natCast_add,← Semiring.natCast_succ,show m-q-1+q+1 = m by omega]
  have pt : point (along F r m) i =
      (((m-q-1:Nat):R)+1-t,((r+q:Nat):R)+t) := by
    rw [point,eq]
    simp only [move,along,diagonal,Semiring.natCast_add,Prod.mk.injEq]
    grind
  rw [pt]
  refine ⟨?_,direct_support (tiles q hq) lo hi⟩
  have tot := room
  have := OrderedRing.natCast_nonneg (R:=R) (a:=m-q-1)
  have := OrderedRing.natCast_nonneg (R:=R) (a:=r+q)
  rw [Semiring.natCast_add] at tot
  simp only [Room,along,Semiring.natCast_add] at *
  grind

theorem roof_supply {d : Lengths} {F : Frame R d} {y n : Nat} (tiling : Scene L K)
    (metric : Metric L (level F (y+1)) d) (room : ((y+1+n:Nat):R) ≤ K)
    (tiles : ∀ q : Nat, q < n → inverse (q:R) (y:R) ∈ L) :
    Supply L (level F (y+1)) d (n*d.b) := by
  apply build_supply tiling (.inl rfl) metric
  intro i lt
  obtain ⟨q,hq,t,lo,hi,eq⟩ := cell (level F (y+1)) F.stepB lt
  have pt : point (level F (y+1)) i = ((q:R)+t,(y:R)+1) := by
    rw [point,eq]
    simp only [move,level,horizontal,Semiring.natCast_succ,Prod.mk.injEq]
    grind
  rw [pt]
  refine ⟨?_,inverse_support (tiles q hq) lo hi⟩
  have tot : ((y+1+q+1:Nat):R) ≤ K := by
    rcases Nat.eq_or_lt_of_le (show y+1+q+1 ≤ y+1+n by omega) with eq|lt
    · rw [eq];exact room
    have := cast_less (R:=R) lt
    grind
  have := OrderedRing.natCast_nonneg (R:=R) (a:=q)
  have := OrderedRing.natCast_nonneg (R:=R) (a:=y)
  rw [Semiring.natCast_succ,Semiring.natCast_add,Semiring.natCast_succ] at tot
  simp only [Room,level]
  grind


end Forced
