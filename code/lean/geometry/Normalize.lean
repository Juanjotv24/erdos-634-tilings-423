import Region

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}

variable {U : Tile R} {x y : R}

def Standard (T : Tile R) := ∃ x y, T = direct x y ∨ T = inverse x y

theorem standard_unique (a : Standard T) (b : Standard U) (same : Same T U) :
    T = U := by
  obtain ⟨x,y,h⟩ := a
  obtain ⟨s,t,g⟩ := b
  have one := OrderedRing.zero_lt_one (R:=R)
  have corners (V : Tile R) (i j : R) (v : V = direct i j ∨ V = inverse i j) :
      Closed V (i+1,j) ∧ Closed V (i,j+1) := by
    rcases v with rfl|rfl <;>
      simp only [Closed,direct,inverse,List.forall_mem_cons,val] <;> grind
  have bound (V : Tile R) (i j : R) (v : V = direct i j ∨ V = inverse i j)
      (X Y : R) (a : Closed V (X+1,Y)) (b : Closed V (X,Y+1)) :
      i = X ∧ j = Y := by
    rcases v with rfl|rfl <;>
      simp only [Closed,direct,inverse,List.forall_mem_cons,val] at a b <;> grind
  obtain ⟨rfl,rfl⟩ := bound U s t g x y ((same.1 _).mp (corners T x y h).1)
    ((same.1 _).mp (corners T x y h).2)
  have test := same.1 (s,t)
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;>
    simp only [Closed,direct,inverse,List.forall_mem_cons,val] at test <;> grind

def CanWrite (T : Tile R) := ∃ U, Standard U ∧ Same T U

open Classical in
noncomputable def rewriteTile (T : Tile R) : Tile R :=
  if h : CanWrite T then Classical.choose h else T

noncomputable def normalized (L : List (Tile R)) := L.map rewriteTile

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem rewrite_spec (T : Tile R) :
    Same T (rewriteTile T) ∧ (Standard (rewriteTile T) ∨ rewriteTile T = T) := by
  unfold rewriteTile
  split
  · next h => exact ⟨(Classical.choose_spec h).2,.inl (Classical.choose_spec h).1⟩
  · exact ⟨Same.ident T,.inr rfl⟩

theorem rewrite_unique (a : Standard U) (same : Same (rewriteTile T) U) :
    rewriteTile T = U := by
  have h : CanWrite T := ⟨U,a,(rewrite_spec T).1.join same⟩
  have st : Standard (rewriteTile T) := by
    unfold rewriteTile
    rw [dite_eq_left h]
    exact (Classical.choose_spec h).1
  exact standard_unique st a same

theorem normalized_canonical (L : List (Tile R)) : Canonical (normalized L) where
  lower := by
    intro V f g h x y hv m
    obtain ⟨U,_,rfl⟩ := List.mem_map.mp hv
    exact rewrite_unique ⟨x,y,.inl rfl⟩ (lower_region m)
  upper := by
    intro V f g h x y hv m
    obtain ⟨U,_,rfl⟩ := List.mem_map.mp hv
    exact rewrite_unique ⟨x,y,.inr rfl⟩ (upper_region m)

theorem normalized_dissection (tiles : Dissection d L k) :
    Dissection d (normalized L) k where
  shape := by
    intro V hv
    obtain ⟨U,lu,rfl⟩ := List.mem_map.mp hv
    rcases (rewrite_spec U).2 with ⟨x,y,eq|eq⟩|eq
    · rw [eq]; exact direct_shape d _ _
    · rw [eq]; exact inverse_shape d _ _
    · rw [eq]; exact tiles.shape U lu
  inside := by
    intro V hv p closed
    obtain ⟨U,lu,rfl⟩ := List.mem_map.mp hv
    exact tiles.inside U lu _ (((rewrite_spec U).1.1 p).mpr closed)
  cover := by
    intro p hp
    obtain ⟨U,lu,closed⟩ := tiles.cover p hp
    exact ⟨rewriteTile U,List.mem_map.mpr ⟨U,lu,rfl⟩,((rewrite_spec U).1.1 p).mp closed⟩
  pack := by
    intro V hv W hw p a b
    obtain ⟨U,lu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨Z,lz,rfl⟩ := List.mem_map.mp hw
    exact congrArg rewriteTile (tiles.pack U lu Z lz p
      (((rewrite_spec U).1.2 p).mpr a) (((rewrite_spec Z).1.2 p).mpr b))

end Seam
