import PolyDescent

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
variable {L : List (Tile R)} {p v : Point R} {K : R}

def Delta (K : R) (p : Point R) := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ K

structure Tiling (L : List (Tile R)) (K : R) : Prop where
  inside : ∀ T ∈ L, ∀ q, Closed T q → Delta K q
  cover : ∀ q, Delta K q → ∃ T ∈ L, Closed T q
  pack : Packing L
  normal : ∀ T ∈ L, ∀ f ∈ T, f.x ≠ 0 ∨ f.y ≠ 0

def Room (K : R) (p v : Point R) :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < K ∧
  (v = horizontal ∨ (v = diagonal ∧ 0 < p.1))

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Tiling.fits (h : Tiling L K) : Fits L :=
  fun T ht q closed => (h.inside T ht q closed).1

theorem Tiling.covered (h : Tiling L K) (room : Room K p v) : Covered L p v := by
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

theorem Tiling.regular (h : Tiling L K) (dir : v = horizontal ∨ v = diagonal) :
    Regular L v := by
  intro T lt f hf flat
  have := h.normal T lt f hf
  rcases dir with eq|eq <;> subst v <;>
    simp only [horizontal,diagonal,up,slope] at flat ⊢ <;> grind

/-- A nonzero lower segment, a supporting face, and a strictly
    interior point below its supporting line. -/
def Support (L : List (Tile R)) (p v : Point R) :=
  ∃ T ∈ L, ∃ l s h : R, 0 < l ∧ 0 < h ∧ Closed T p ∧ Closed T (move p v l) ∧
    Inside T (move (move p v s) down h) ∧
    ∃ f ∈ T, val f p = 0 ∧ slope f v = 0

theorem lower_segment {T : Tile R} {l s h t : R} (ht : 0 < t) (tl : t < l)
    (hh : 0 < h) (a : Closed T p) (b : Closed T (move p v l))
    (inside : Inside T (move (move p v s) down h)) (f : Face R) (hf : f ∈ T) :
    0 < val f (move p v t) ∨
    (val f (move p v t) = 0 ∧ 0 < slope f down) := by
  have left := a f hf
  have right := b f hf
  have int := inside f hf
  simp only [travel] at right int ⊢
  have neg : -t < 0 := by grind
  have pos : 0 < l-t := by grind
  rcases signs (a := val f p + slope f v*t) (b := slope f v) neg pos
      (by grind) (by grind) with good|⟨eq,flat⟩
  · exact .inl good
  · refine .inr ⟨eq,positive_factor hh ?_⟩
    rw [flat] at int eq
    grind

theorem backed_of_support (support : Support L p v) : Backed L p v := by
  obtain ⟨T,lt,l,s,h,hl,hh,a,b,inside,f,hf,z,flat⟩ := support
  refine ⟨l,hl,fun t ht tl => ⟨T,lt,?_,?_⟩⟩
  · apply eventually_all T (fun g u => 0 < val g (move (move p v t) down u))
    intro g hg
    rcases lower_segment ht tl hh a b inside g hg with pos|⟨eq,rise⟩
    · exact (affine_pos (slope g down) pos).mono fun u hu => by rw [travel];exact hu
    · refine ⟨1, OrderedRing.zero_lt_one, fun u hu _ => ?_⟩
      dsimp only
      rw [travel,eq]
      have := OrderedRing.mul_pos rise hu
      grind
  · have neg : 0 < -(slope f up) := by
      have int := inside f hf
      rw [travel,travel,z,flat] at int
      have := positive_factor (a := slope f down) hh (by grind)
      simp only [slope,up,down] at this ⊢
      grind
    refine ⟨1, OrderedRing.zero_lt_one, fun u hu _ closed => ?_⟩
    have nonneg := closed f hf
    rw [travel,travel,z,flat] at nonneg
    have := OrderedRing.mul_pos neg hu
    grind

end Seam
