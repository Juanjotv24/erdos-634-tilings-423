import GeoGerms

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

abbrev Point (R : Type) := R × R

structure Face (R : Type) where
  x : R
  y : R
  z : R

abbrev Tile (R : Type) := List (Face R)
def val (f : Face R) (p : Point R) := f.x*p.1 + f.y*p.2 + f.z
def slope (f : Face R) (v : Point R) := f.x*v.1 + f.y*v.2
def move (p v : Point R) (s : R) : Point R := (p.1+v.1*s,p.2+v.2*s)
def up : Point R := (0,1)
def Inside (T : Tile R) (p : Point R) := ∀ f ∈ T, 0 < val f p
def Closed (T : Tile R) (p : Point R) := ∀ f ∈ T, 0 ≤ val f p

omit [LT R] [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem travel (f : Face R) (p v : Point R) (s : R) :
    val f (move p v s) = val f p + slope f v*s := by
  simp only [val,slope,move]
  grind

/-- Two closed points on opposite sides of p, and a strict point
    on the side selected by the upward transversal. -/
def Across (T : Tile R) (p v : Point R) : Prop :=
  ∃ l r s h : R, l < 0 ∧ 0 < r ∧ 0 < h ∧
    Closed T (move p v l) ∧ Closed T (move p v r) ∧
    Inside T (move (move p v s) up h)

theorem signs {a b l r : R} (hl : l < 0) (hr : 0 < r)
    (left : 0 ≤ a + b*l) (right : 0 ≤ a + b*r) :
    0 < a ∨ (a = 0 ∧ b = 0) := by
  by_cases pos : 0 < b
  · have := OrderedRing.mul_pos pos (show 0 < -l by grind)
    grind
  by_cases neg : b < 0
  · have := OrderedRing.mul_pos (show 0 < -b by grind) hr
    grind
  have z : b = 0 := by grind
  rw [z] at left
  grind

theorem positive_factor {a b : R} (hb : 0 < b) (h : 0 < a*b) : 0 < a := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ -a by grind) (Std.le_of_lt hb)
  grind

variable {T U : Tile R} {p v w : Point R}

theorem Across.face (h : Across T p v) (f : Face R) (hf : f ∈ T) :
    0 < val f p ∨ (val f p = 0 ∧ slope f v = 0 ∧ 0 < slope f up) := by
  obtain ⟨l,r,s,t,hl,hr,ht,L,M,N⟩ := h
  have a := L f hf
  have b := M f hf
  have c := N f hf
  simp only [travel] at a b c
  rcases signs hl hr a b with ok|⟨eq,flat⟩
  · exact .inl ok
  · exact .inr ⟨eq,flat,positive_factor ht (by rw [eq,flat] at c; grind)⟩

theorem Across.enters (h : Across T p v) :
    Soon (fun t => Inside T (move p up t)) := by
  apply eventually_all T (fun f t => 0 < val f (move p up t))
  intro f hf
  simp only [travel]
  rcases h.face f hf with pos|⟨eq,_,rise⟩
  · exact affine_pos _ pos
  · exact ⟨1, OrderedRing.zero_lt_one, fun _ ht _ => by
      rw [eq]; have := OrderedRing.mul_pos rise ht; grind⟩

def Packing (L : List (Tile R)) : Prop :=
  ∀ T ∈ L, ∀ U ∈ L, ∀ q, Inside T q → Inside U q → T = U

/-- An active face rules out treating two transverse segments
    as the same tile, even at a non-edge-to-edge junction. -/
theorem obstruction {L : List (Tile R)} (pack : Packing L)
    (lt : T ∈ L) (lu : U ∈ L) (a : Across T p v) (b : Across U p w)
    (active : ∃ f ∈ T, val f p = 0 ∧ slope f w ≠ 0) : False := by
  obtain ⟨q,_,h,k⟩ := (a.enters.both b.enters).sample
  have eq := pack T lt U lu _ h k
  subst U
  obtain ⟨f,hf,z,s⟩ := active
  rcases b.face f hf with pos|flat
  · exact (Std.ne_of_lt pos) z.symm
  · exact s flat.2.1

end Seam
