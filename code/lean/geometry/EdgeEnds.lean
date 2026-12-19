import EdgeCover

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

variable {T : Tile R} {p v : Point R} {L : List (Tile R)}

def Regular (L : List (Tile R)) (v : Point R) : Prop :=
  ∀ T ∈ L, ∀ f ∈ T, slope f v = 0 → slope f up ≠ 0

def Start (T : Tile R) (p v : Point R) : Prop :=
  Rim T p v ∧ ∃ f ∈ T, val f p = 0 ∧ 0 < slope f v

def Through (L : List (Tile R)) (p v : Point R) : Prop :=
  ∃ T ∈ L, Across T p v ∧ ∃ f ∈ T, val f p = 0

theorem Rim.rise (reg : Regular L v) (lt : T ∈ L) (h : Rim T p v)
    (f : Face R) (hf : f ∈ T) (z : val f p = 0) (flat : slope f v = 0) :
    0 < slope f up := by
  obtain ⟨s,t,ht,c⟩ := h.2.2
  have b := c f hf
  rw [travel,travel,z,flat] at b
  have ne := reg T lt f hf flat
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos (show 0 < -(slope f up) by grind) ht
  grind

/-- If there is no entering facet, the rim continues backwards. -/
theorem Rim.endpoint (reg : Regular L v) (lt : T ∈ L) (h : Rim T p v)
    (cut : ¬ Through L p v) : Start T p v := by
  refine ⟨h,?_⟩
  apply Classical.byContradiction
  intro no
  apply cut
  obtain ⟨f,hf,z,_⟩ := h.1
  refine ⟨T,lt,?_,f,hf,z⟩
  have flat : ∀ g ∈ T, 0 < val g p ∨ (val g p = 0 ∧ slope g v = 0) := by
    intro g hg
    rcases h.2.1 g hg with yes|⟨eq,ge⟩
    · exact .inl yes
    have le : ¬ 0 < slope g v := fun gt => no ⟨g,hg,eq,gt⟩
    exact .inr ⟨eq,by grind⟩
  have line (b : R) : Soon fun t => Closed T (move p v (b*t)) := by
    apply eventually_all T (fun g t => 0 ≤ val g (move p v (b*t)))
    intro g hg
    rw [show (fun t => 0 ≤ val g (move p v (b*t))) =
      (fun t => 0 ≤ val g p + (slope g v*b)*t) by
        funext; rw [travel,Semiring.mul_assoc]]
    rcases flat g hg with pos|⟨_,eq⟩
    · exact (affine_pos _ pos).mono fun _ ht => Std.le_of_lt ht
    · exact ⟨1, OrderedRing.zero_lt_one, fun _ _ _ => by rw [eq]; grind⟩
  have top : Soon fun t => Inside T (move (move p v 0) up t) := by
    apply eventually_all T (fun g t => 0 < val g (move (move p v 0) up t))
    intro g hg
    simp only [travel]
    rcases flat g hg with pos|⟨eq,zero⟩
    · exact affine_pos _ (by grind)
    · refine ⟨1, OrderedRing.zero_lt_one, fun _ ht _ => ?_⟩
      have := OrderedRing.mul_pos (Rim.rise reg lt h g hg eq zero) ht
      grind
  obtain ⟨a,ha,aa⟩ := (line (-1)).sample
  obtain ⟨b,hb,bb⟩ := (line 1).sample
  obtain ⟨t,ht,tt⟩ := top.sample
  exact ⟨-1*a,1*b,0,t,by grind,by grind,ht,aa,bb,tt⟩

theorem starts (pack : Packing L) (reg : Regular L v) (cover : Covered L p v)
    (back : Backed L p v) (cut : ¬ Through L p v) :
    ∃ T ∈ L, Start T p v := by
  obtain ⟨T,lt,h⟩ := rim_of_cover pack cover back
  exact ⟨T,lt,Rim.endpoint reg lt h cut⟩

def horizontal : Point R := (1,0)
def diagonal : Point R := (-1,1)

theorem diagonal_stops (pack : Packing L) (d : Through L p diagonal) :
    ¬ Through L p horizontal := by
  obtain ⟨T,lt,a,f,hf,z⟩ := d
  rintro ⟨U,lu,b,_⟩
  refine obstruction pack lt lu a b ⟨f,hf,z,?_⟩
  have info := a.face f hf
  simp only [slope,diagonal,horizontal,up] at info ⊢
  grind

end Seam
