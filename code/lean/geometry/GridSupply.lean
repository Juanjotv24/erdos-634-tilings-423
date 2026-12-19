import GridTiles
namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {F : Frame R d} {D : Diagram}
  {r m j k : Nat}

theorem cell (A : Track R) {s n i : Nat} (step : (s:R)*A.unit = 1)
    (lt : i < n*s) : ∃ q : Nat, q < n ∧ ∃ t : R, 0 ≤ t ∧ t < 1 ∧ dist A i = (q:R)+t := by
  have pos : 0 < s := by
    by_cases h : s = 0
    · simp [h] at lt
    omega
  let q := i/s
  have small : q < n := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have lo : q*s ≤ i := Nat.div_mul_le_self i s
  have hi : i < (q+1)*s := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have factor (a : Nat) : dist A (a*s) = (a:R) := by
    rw [dist,Semiring.natCast_mul,Semiring.mul_assoc,step]
    grind
  have lower : (q:R) ≤ dist A i := by
    rw [← factor q]
    rcases Nat.eq_or_lt_of_le lo with eq|less
    · rw [eq]; exact Std.le_refl _
    exact Std.le_of_lt (dist_mono A less)
  have upper := dist_mono A hi
  rw [factor,Semiring.natCast_succ] at upper
  exact ⟨q,small,dist A i - (q:R),by grind,by grind,by grind⟩

def Metric (L : List (Tile R)) (A : Track R) (d : Lengths) :=
  ∀ i, ∀ T ∈ L, Start T (point A i) A.dir →
    ∃ e, Full T (point A i) A.dir (dist A (length d e))

theorem supply_of_cells {A : Track R} {n : Nat}
    (tiling : Tiling L (k:R)) (dir : A.dir = horizontal ∨ A.dir = diagonal)
    (metric : Metric L A d)
    (cells : ∀ i, i < n → Room (k:R) (point A i) A.dir ∧ Support L (point A i) A.dir) :
    Supply L A d n :=
  ⟨tiling.regular dir, fun i lt => tiling.covered (cells i lt).1,
   fun i lt => backed_of_support (cells i lt).2,fun i _ => metric i⟩

theorem cast_less {a b : Nat} (h : a < b) : (a:R) < (b:R) := by
  obtain ⟨u,eu⟩ : ∃ u, b = a+u.succ := ⟨b-a-1,by omega⟩
  rw [eu,Semiring.natCast_add,Semiring.natCast_succ]
  have := OrderedRing.natCast_nonneg (R:=R) (a:=u)
  have := OrderedRing.zero_lt_one (R:=R)
  grind

/-- At height r+t, only the last direct tile of the truncated row is needed. -/
theorem along_cells (tiling : Tiling L (k:R)) (metric : Metric L (along F r m) d)
    (room : r+m < k) (le : j ≤ m)
    (tiles : ∀ q : Nat, q < j → direct ((m-q-1:Nat):R) ((r+q:Nat):R) ∈ L) :
    Supply L (along F r m) d (j*d.a) := by
  apply supply_of_cells tiling (.inr rfl) metric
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
  have tot := cast_less (R:=R) room
  have := OrderedRing.natCast_nonneg (R:=R) (a:=m-q-1)
  have := OrderedRing.natCast_nonneg (R:=R) (a:=r+q)
  rw [Semiring.natCast_add] at tot
  simp only [Room,along,Semiring.natCast_add] at *
  grind

theorem level_cells {y n : Nat} (tiling : Tiling L (k:R))
    (metric : Metric L (level F (y+1)) d) (room : y+1+n < k)
    (tiles : ∀ q : Nat, q < n → inverse (q:R) (y:R) ∈ L) :
    Supply L (level F (y+1)) d (n*d.b) := by
  apply supply_of_cells tiling (.inl rfl) metric
  intro i lt
  obtain ⟨q,hq,t,lo,hi,eq⟩ := cell (level F (y+1)) F.stepB lt
  have pt : point (level F (y+1)) i = ((q:R)+t,(y:R)+1) := by
    rw [point,eq]
    simp only [move,level,horizontal,Semiring.natCast_succ,Prod.mk.injEq]
    grind
  rw [pt]
  refine ⟨?_,inverse_support (tiles q hq) lo hi⟩
  have tot := cast_less (R:=R) (show y+1+q+1 < k by omega)
  have := OrderedRing.natCast_nonneg (R:=R) (a:=q)
  have := OrderedRing.natCast_nonneg (R:=R) (a:=y)
  rw [Semiring.natCast_succ,Semiring.natCast_add,Semiring.natCast_succ] at tot
  simp only [Room,level]
  grind

end Seam
