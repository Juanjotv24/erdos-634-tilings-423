import Longest

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}
variable {r n : Nat} {D : Track R}

def turn (d : Lengths) : Lengths := ⟨d.a,d.c,d.b,d.f⟩
def flipFace (l : Face R) : Face R := ⟨l.y,l.x,l.z⟩
def flipTile (U : Tile R) := U.map flipFace
def flipList (M : List (Tile R)) := M.map flipTile

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem flip_val (l : Face R) (p : Point R) :
    val (flipFace l) p = val l p.swap := by
  simp only [val,flipFace,Prod.swap];grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem flip_dist (p q : Point R) :
    distance2 (turn d) p.swap q.swap = distance2 d p q := by
  simp only [distance2,turn,Prod.swap,sq];grind

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem flip_region (T : Tile R) (p : Point R) :
    (Closed (flipTile T) p ↔ Closed T p.swap) ∧ (Inside (flipTile T) p ↔ Inside T p.swap) := by
  simp only [Closed,Inside,flipTile,List.forall_mem_map,flip_val]
  exact ⟨True.intro,True.intro⟩

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Marked.transposed (a : Marked T f g h p q u) :
    Marked (flipTile T) (flipFace f) (flipFace g) (flipFace h) p.swap q.swap u.swap := by
  constructor
  · intro l
    simp only [flipTile,List.mem_map,a.faces]
    grind
  · simp only [flip_val,Prod.swap_swap];exact a.first
  · simp only [flip_val,Prod.swap_swap]; exact a.second
  · simp only [flip_val,Prod.swap_swap]; exact a.third

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Shape.transposed (sh : Shape d T) : Shape (turn d) (flipTile T) := by
  obtain ⟨_,_,_,_,_,_,m,ha,hb,hc⟩ := sh
  refine ⟨_,_,_,_,_,_,m.flip.transposed,?_,?_,?_⟩
  · rw [flip_dist,distance_symm];exact ha
  · rw [flip_dist,distance_symm];exact hc
  · rw [flip_dist,distance_symm];exact hb

theorem flip_delta {K : R} {p : Point R} (a : Delta K p) : Delta K p.swap := by
  simp only [Delta,Prod.swap] at *
  grind

theorem Dissection.transposed (a : Dissection d L k) :
    Dissection (turn d) (flipList L) k where
  shape := by
    intro V hv
    obtain ⟨U,lu,rfl⟩ := List.mem_map.mp hv
    exact (a.shape U lu).transposed
  inside := by
    intro V hv p closed
    obtain ⟨U,lu,rfl⟩ := List.mem_map.mp hv
    exact flip_delta (a.inside U lu _ ((flip_region U p).1.mp closed))
  cover := by
    intro p hp
    obtain ⟨U,lu,closed⟩ := a.cover _ (flip_delta hp)
    exact ⟨_,List.mem_map.mpr ⟨U,lu,rfl⟩,(flip_region U p).1.mpr closed⟩
  pack := by
    intro V hv W hw p b c
    obtain ⟨U,lu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨Z,lz,rfl⟩ := List.mem_map.mp hw
    exact congrArg flipTile (a.pack U lu Z lz p.swap
      ((flip_region U p).2.mp b) ((flip_region Z p).2.mp c))

end Seam
