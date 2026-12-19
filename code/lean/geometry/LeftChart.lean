import Block423

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

/-- Straighten the opposite bank, preserving the metric after swapping
    the length labels. The second coordinate points into the left tile. -/
def shear (R : Type) [Field R] : R := 31*(15:R)⁻¹
def across (p : Point R) : Point R := (p.2+shear R*p.1,-p.1)
def undo (p : Point R) : Point R := (-p.2,p.1+shear R*p.2)
def sideFace (l : Face R) : Face R := ⟨l.y,shear R*l.y-l.x,l.z⟩
def sideTile (T : Tile R) := T.map sideFace
def sideList (L : List (Tile R)) := L.map sideTile

theorem shear_eq (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] : 15*shear R=31 := by
  have := Field.mul_inv_cancel (a:=(15:R)) (by grind)
  unfold shear;grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem undo_across (p : Point R) : undo (across p) = p := by
  cases p;simp only [undo,across,Prod.mk.injEq];grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem side_val (l : Face R) (p : Point R) : val (sideFace l) p = val l (undo p) := by
  simp only [val,sideFace,undo];grind

theorem side_metric (p q : Point R) :
    distance2 fixed (across p) (across q) = distance2 tileSize p q := by
  rw [translated]
  have := shear_eq R
  simp only [distance2,fixed,across,sq]
  grind

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem side_region (T : Tile R) (p : Point R) :
    (Closed (sideTile T) p ↔ Closed T (undo p)) ∧ (Inside (sideTile T) p ↔ Inside T (undo p)) := by
  simp only [Closed,Inside,sideTile,List.forall_mem_map,side_val]
  exact ⟨True.intro,True.intro⟩

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem marked_side (a : Marked T f g h p q w) :
    Marked (sideTile T) (sideFace f) (sideFace g) (sideFace h) (across p) (across q) (across w) := by
  constructor
  · intro l
    simp only [sideTile,List.mem_map,a.faces];grind
  · simp only [side_val,undo_across];exact a.first
  · simp only [side_val,undo_across];exact a.second
  · simp only [side_val,undo_across];exact a.third

theorem side_shapes (sh : Shaped tileSize L) : Shaped fixed (sideList L) := by
  intro V hv
  obtain ⟨T,lt,rfl⟩ := List.mem_map.mp hv
  obtain ⟨_,_,_,_,_,_,m,ha,hb,hc⟩ := sh T lt
  refine ⟨_,_,_,_,_,_,marked_side m.flip,?_,?_,?_⟩
  · rw [side_metric,distance_symm];exact ha
  · rw [side_metric,distance_symm];exact hc
  · rw [side_metric,distance_symm];exact hb

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem side_pack (pack : Packing L) : Packing (sideList L) := by
  intro V hv W hw p b c
  obtain ⟨T,lt,rfl⟩ := List.mem_map.mp hv
  obtain ⟨Z,lz,rfl⟩ := List.mem_map.mp hw
  exact congrArg sideTile (pack T lt Z lz (undo p)
    ((side_region T p).2.mp b) ((side_region Z p).2.mp c))

def bankFrame (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] : Frame R fixed :=
  calibrated R fixed (by decide) (by decide)

abbrev wall (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] := level (bankFrame R) 0

theorem unit15 (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] : 15*(bankFrame R).db=1 := by
  have step := (bankFrame R).stepB
  change ((15:Nat):R)*(bankFrame R).db = 1 at step
  grind

/-- The oblique chart places the base point U physical units from the
    left corner. The two legs have directions (-209,256) and (-1,1). -/
def Target (U K : R) (p : Point R) :=
  0 ≤ p.2 ∧ p.1+p.2 ≤ K ∧ 0 ≤ 16*U + 256*p.1 + 209*p.2

structure Tiled (L : List (Tile R)) (U K : R) : Prop where
  shape : Shaped tileSize L
  norm : Canonical L
  pack : Packing L
  base : U+16*K=141
  inside : ∀ T ∈ L, ∀ p, Closed T p → Target U K p
  cover : ∀ p, Target U K p → ∃ T ∈ L, Closed T p

theorem Tiled.scene (a : Tiled L U K) (pos : 0 < U) : Scene L K := by
  refine ⟨a.pack,a.shape,a.norm,?_,?_⟩
  · intro T lt p cl;obtain ⟨x,y,_⟩ := a.inside T lt p cl;exact ⟨x,y⟩
  intro p hp
  obtain ⟨x,y,z⟩ := hp
  exact a.cover p ⟨y,z,by grind⟩

theorem side_cover (a : Tiled L U K) (pos : 0 < U) {x : R} (lo : 0 ≤ x) (hi : x < K) :
    Covered (sideList L) (x,0) horizontal := by
  refine ⟨K-x,by grind,fun s hs small => ?_⟩
  obtain ⟨b,hb,bs,bu⟩ : ∃ b, 0 < b ∧ b < K-x-s ∧ b < U := by
    by_cases h : U < K-x-s
    · obtain ⟨b,hb,tiny⟩ := smaller pos
      exact ⟨b,hb,by grind,tiny⟩
    obtain ⟨b,hb,tiny⟩ := smaller (show 0 < K-x-s by grind)
    exact ⟨b,hb,tiny,by grind⟩
  have := unit15 R
  have u : 15*(b*(bankFrame R).db)=b := by grind
  refine ⟨b*(bankFrame R).db,by grind,fun t ht tiny => ?_⟩
  have c := shear_eq R
  have d : 15*(shear R*t)=31*t := by grind
  let p := move (move (x,0) horizontal s) up t
  have mem : Target U K (undo p) := by
    simp only [p,Target,undo,move,up,horizontal];grind
  obtain ⟨T,lt,cl⟩ := a.cover _ mem
  exact ⟨_,List.mem_map.mpr ⟨T,lt,rfl⟩,(side_region T p).1.mpr cl⟩

end Forced
