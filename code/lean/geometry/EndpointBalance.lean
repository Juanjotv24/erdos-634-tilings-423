import Sectors

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
variable {v n : Point R} {A B C : Tile R}

structure Corners (L : List (Tile R)) (V : Tile R) (p v n : Point R) : Prop where
  pp : PartitionAt L V p v n
  pm : PartitionAt L V p v (back n)
  mp : PartitionAt L V p (back v) n
  mm : PartitionAt L V p (back v) (back n)

theorem all_corners (reg : RegularPair v n) (sh : Shaped tileSize L)
    (normals : ∀ f ∈ V, f.x≠0 ∨ f.y≠0)
    (part : ∀ q, Closed V q ↔ ∃ T ∈ L, Closed T q) : Corners L V p v n := by
  constructor
  all_goals
    refine sector_partition ?_ sh normals part
    intro f nf
    have := reg f nf
    first | exact this | (simp only [slope_back];grind)

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem outer_balance (part : Corners L V p v n) (a : Tip V p v n) :
    ∃ B ∈ L, Tip B p v n := by
  obtain ⟨B,lb,b⟩ := part.pp.mp a.1
  exact ⟨B,lb,b,fun e => a.2.1 (part.pm.mpr ⟨B,lb,e⟩),
    fun e => a.2.2 (part.mp.mpr ⟨B,lb,e⟩)⟩

/-- A directed endpoint either belongs to the target, or is balanced
    on the same ray or the opposite ray. The opposite-ray case allows
    a single tile to straddle the point on the far bank. -/
theorem inner_balance (part : Corners L V p v n) (pack : Packing L)
    (la : A ∈ L) (a : Tip A p v n) :
    Tip V p v n ∨ ∃ B ∈ L, Tip B p v (back n) ∨ Tip B p (back v) n := by
  have pp := part.pp.mpr ⟨A,la,a.1⟩
  have finish (mp : Sector V p (back v) n)
      (stop : ∀ C ∈ L, Sector C p (back v) n → ¬ Sector C p (back v) (back n)) :
      ∃ C ∈ L, Tip C p v (back n) ∨ Tip C p (back v) n := by
    obtain ⟨C,lc,c⟩ := part.mp.mp mp
    refine ⟨C,lc,.inr ⟨c,stop C lc c,?_⟩⟩
    rw [back_back]
    intro e
    have := single_sector pack la lc a.1 e
    subst C;exact a.2.2 c
  by_cases pm : Sector V p v (back n)
  · obtain ⟨B,lb,b⟩ := part.pm.mp pm
    have notpp : ¬ Sector B p v n := by
      intro e
      have := single_sector pack la lb a.1 e
      subst B;exact a.2.1 b
    right
    by_cases mm : Sector B p (back v) (back n)
    · have mp : Sector V p (back v) n := by
        apply Classical.byContradiction
        intro bad
        have no := no_diagonal (part.mm.mpr ⟨B,lb,mm⟩) (by rwa [back_back])
        rw [back_back,back_back] at no;exact no pp
      apply finish mp
      intro C lc c d
      have := single_sector pack lb lc mm d
      subst C
      have no := no_diagonal b (by rwa [back_back])
      rw [back_back] at no;exact no c
    exact ⟨B,lb,.inl ⟨b,by rwa [back_back],mm⟩⟩
  by_cases mp : Sector V p (back v) n
  · exact .inr (finish mp fun C lc _ d => no_diagonal pp pm (part.mm.mpr ⟨C,lc,d⟩))
  exact .inl ⟨pp,pm,mp⟩

end Trace423
