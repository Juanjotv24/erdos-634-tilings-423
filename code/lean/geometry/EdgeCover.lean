import PolyEdges

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

variable {T : Tile R} {p v : Point R} {L : List (Tile R)}

def down : Point R := (0,-1)

def Repeats (T : Tile R) (p v : Point R) : Prop :=
  Often fun s => Often fun t => Closed T (move (move p v s) up t)

def Covered (L : List (Tile R)) (p v : Point R) : Prop :=
  Soon fun s => Soon fun t => ∃ T ∈ L, Closed T (move (move p v s) up t)

theorem recurrent (h : Covered L p v) : ∃ T ∈ L, Repeats T p v := by
  apply one_recurs L (fun T s => Often fun t => Closed T (move (move p v s) up t))
  exact h.often.mono fun s hs => one_recurs L _ hs.often

theorem Repeats.base (h : Repeats T p v) (f : Face R) (hf : f ∈ T) :
    Often fun s => 0 ≤ val f p + slope f v*s := by
  apply Often.mono h
  intro s hs
  rw [← travel]
  exact limit (b := slope f up) (hs.mono fun t ht => by
    rw [← travel]; exact ht f hf)

theorem Repeats.front (h : Repeats T p v) (f : Face R) (hf : f ∈ T) :
    0 < val f p ∨ (val f p = 0 ∧ 0 ≤ slope f v) := by
  have b := h.base f hf
  have pos := limit b
  obtain ⟨s,hs,_,ok⟩ := b 1 OrderedRing.zero_lt_one
  by_cases neg : slope f v < 0
  · have := OrderedRing.mul_pos (show 0 < -(slope f v) by grind) hs
    grind
  grind

/-- All tiny points in the positive direction are strictly inside
    unless there is a supporting face on the whole line. -/
theorem Repeats.alternative (h : Repeats T p v) :
    (∃ f ∈ T, val f p = 0 ∧ slope f v = 0) ∨
    Soon (fun s => Inside T (move p v s)) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  apply eventually_all T (fun f s => 0 < val f (move p v s))
  intro f hf
  simp only [travel]
  rcases h.front f hf with pos|⟨z,ge⟩
  · exact affine_pos _ pos
  · have ne : slope f v ≠ 0 := fun eq => no ⟨f,hf,z,eq⟩
    refine ⟨1, OrderedRing.zero_lt_one, fun s hs _ => ?_⟩
    have := OrderedRing.mul_pos (show 0 < slope f v by grind) hs
    grind

theorem Inside.tiny (h : Inside T p) (v : Point R) :
    Soon fun t => Inside T (move p v t) := by
  apply eventually_all T (fun f t => 0 < val f (move p v t))
  intro f hf
  simp only [travel]
  exact affine_pos _ (h f hf)

/-- The lower tile may change with s. No edge-to-edge assumption. -/
def Backed (L : List (Tile R)) (p v : Point R) : Prop :=
  Soon fun s => ∃ U ∈ L,
    (Soon fun t => Inside U (move (move p v s) down t)) ∧
    (Soon fun t => ¬ Closed U (move (move p v s) up t))

def Rim (T : Tile R) (p v : Point R) : Prop :=
  (∃ f ∈ T, val f p = 0 ∧ slope f v = 0) ∧
  (∀ f ∈ T, 0 < val f p ∨ (val f p = 0 ∧ 0 ≤ slope f v)) ∧
  (∃ s t : R, 0 < t ∧ Closed T (move (move p v s) up t))

theorem rim_of_cover (pack : Packing L) (cover : Covered L p v)
    (back : Backed L p v) : ∃ T ∈ L, Rim T p v := by
  obtain ⟨T,lt,h⟩ := recurrent cover
  refine ⟨T,lt,?_,h.front,?_⟩
  · rcases h.alternative with ok|openLine
    · exact ok
    obtain ⟨s,near,inside,U,lu,lower,above⟩ := Often.meet h (openLine.both back)
    obtain ⟨_,_,a,b⟩ := ((inside.tiny down).both lower).sample
    have eq := pack T lt U lu _ a b
    subst U
    obtain ⟨_,yes,no⟩ := near.meet above
    exact False.elim (no yes)
  · obtain ⟨s,_,_,near⟩ := h 1 OrderedRing.zero_lt_one
    obtain ⟨t,ht,_,yes⟩ := near 1 OrderedRing.zero_lt_one
    exact ⟨s,t,ht,yes⟩

end Seam
