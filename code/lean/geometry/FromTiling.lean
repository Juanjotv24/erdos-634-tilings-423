import BothReadings

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

open Letter
variable {p₀ q₀ l r₀ xs ys : List Letter} {b : Bool}
variable {v₀ : List Bool}

/-- The target in the original left-corner chart. No canonical form,
    boundary partition or selected run is part of this definition. -/
structure Dissection423 (L : List (Tile R)) (K : R) : Prop where
  width : 16*K=141
  shape : Shaped tileSize L
  inside : ∀ T ∈ L, ∀ p, Closed T p → Target 0 K p
  cover : ∀ p, Target 0 K p → ∃ T ∈ L, Closed T p
  pack : Packing L

/-- Check the actual side lengths in the same quadratic form as the tiles. -/
theorem target_sizes (width : 16*K=141) :
    let A : Point R := (K-48,48)
    Target 0 K (O R) ∧ Target 0 K (K,0) ∧ Target 0 K A ∧
    distance2 tileSize (O R) (K,0)=sq 141 ∧
    distance2 tileSize (O R) A=sq 192 ∧ distance2 tileSize (K,0) A=sq 192 := by
  have sqK := congrArg (fun x => x*x) width
  simp only [Target,O,translated,sq];grind

theorem normalize423 (a : Dissection423 L K) : Tiled (normalized L) 0 K where
  norm := normalized_canonical _
  base := by have := a.width;grind
  shape := by
    intro V hv
    obtain ⟨D,ld,rfl⟩ := List.mem_map.mp hv
    exact normalized_shape (a.shape D ld)
  inside := by
    intro V hv p closed
    obtain ⟨D,ld,rfl⟩ := List.mem_map.mp hv
    exact a.inside D ld p (((rewrite_spec D).1.1 p).mpr closed)
  cover := by
    intro p hp
    obtain ⟨D,ld,closed⟩ := a.cover p hp
    exact ⟨rewriteTile D,List.mem_map.mpr ⟨D,ld,rfl⟩,((rewrite_spec D).1.1 p).mp closed⟩
  pack := by
    intro V hv W hw p b c
    obtain ⟨D,ld,rfl⟩ := List.mem_map.mp hv
    obtain ⟨Z,lz,rfl⟩ := List.mem_map.mp hw
    exact congrArg rewriteTile (a.pack D ld Z lz p
      (((rewrite_spec D).1.2 p).mpr b) (((rewrite_spec Z).1.2 p).mpr c))

/-- Track the identity of the input dissection through the two changes
    of coordinates. Both transformations preserve tile regions. -/
def Rechart (L M : List (Tile R)) :=
  ∃ d : R, M=(baseShift d).chart (normalized L) ∨ M=(baseReverse d).chart (normalized L)

theorem build_data (a : Dissection423 L K) (size : wide xs=141)
    (read : Reading (normalized L) K [] xs) : BoundaryData (Rechart L) xs := by
  refine ⟨size,?_⟩
  intro l r e
  subst xs
  let d := (wide l:R)*(F R).db
  have off : 16*d=(wide l:R) := anchor_nat _
  let M := normalized L
  have f := forward_reading (normalize423 a) read off
  have b := backward_reading (normalize423 a) read off size
  have mf : Mirrors ((baseShift d).chart M) ((baseReverse d).chart M) := by
    apply mirror_of_maps;intro x y;simp only [baseShift,baseReverse,Prod.mk.injEq];grind
  have mb : Mirrors ((baseReverse d).chart M) ((baseShift d).chart M) := by
    apply mirror_of_maps;intro x y;simp only [baseShift,baseReverse,Prod.mk.injEq];grind
  exact ⟨⟨_,_,_,_,f,b,mf,mb⟩,⟨d,.inl rfl⟩,⟨d,.inr rfl⟩⟩

theorem boundary_data (a : Dissection423 L K) :
    ∃ xs, Reading (normalized L) K [] xs ∧ BoundaryData (Rechart L) xs := by
  obtain ⟨xs,size,r⟩ := read_base (normalize423 a)
  exact ⟨xs,r,build_data a size r⟩

/-- Exactly three 15-edges for every complete reading of this base. -/
theorem exactly_three (a : Dissection423 L K) (size : wide xs=141)
    (read : Reading (normalized L) K [] xs) : numB xs=3 :=
  (inventory_from_boundary (build_data a size read)).1

/-- Geometric alternative before ANY computer exclusions. -/
theorem geometric_alternative (a : Dissection423 L K) :
    (∃ xs, Reading (normalized L) K [] xs ∧ wide xs=141 ∧ numB xs=3) ∧
    ∃ M, Rechart L M ∧ (GridH M 4 ∨ Trap M 5 1 0) := by
  obtain ⟨xs,r,data⟩ := boundary_data a
  obtain ⟨three,where'⟩ := inventory_from_boundary data
  exact ⟨⟨xs,r,data.size,three⟩,where'⟩

theorem selected_from_tiling (a : Dissection423 L K) :
    ∃ M J n p q h t, Rechart L M ∧ Tiled M ((4*p+15*q:Nat):R) J ∧ NoFifteen M ∧
      Scene M J ∧ Selected M n J ∧ Block.Base n p q h t ∧ q+t=3 := by
  obtain ⟨xs,_,data⟩ := boundary_data a
  obtain ⟨M,J,n,p,q,h,t,owner,til,no,scene,sel,base,_⟩ := derive_selection data
  exact ⟨M,J,n,p,q,h,t,owner,til,no,scene,sel,base,(inventory423 scene sel base).1⟩

theorem block_from_tiling (a : Dissection423 L K)
    (ex : Rejects (Rechart L) Block.trapezoids (fun M => Trap M 5 1 0)) :
    ∃ M, Rechart L M ∧ GridH M 4 := by
  obtain ⟨_,_,data⟩ := boundary_data a
  exact block_from_boundary data ex

theorem right_extent {M : List (Tile R)} {V J : R}
    (a : Tiled M U K) (b : Tiled M V J) : U=V := by
  have one := a.base
  have two := b.base
  obtain ⟨T,lt,cl⟩ := a.cover (K,0) (by unfold Target;grind)
  obtain ⟨D,ld,cd⟩ := b.cover (J,0) (by unfold Target;grind)
  have := (b.inside T lt _ cl).2.1
  have := (a.inside D ld _ cd).2.1
  grind

/-- U measures distance from the left corner in the forward reading
    and from the right corner in the reflected reading. -/
def AtOffset (L M : List (Tile R)) (u : Nat) :=
  ∃ d : R, (16*d=(u:R) ∧ M=(baseShift d).chart (normalized L)) ∨
    (141-16*d=(u:R) ∧ M=(baseReverse d).chart (normalized L))

theorem offset {M : List (Tile R)} {J : R} {u : Nat}
    (a : Dissection423 L K) (own : Rechart L M) (b : Tiled M (u:R) J) :
    AtOffset L M u := by
  obtain ⟨d,rfl|rfl⟩ := own
  · exact ⟨d,.inl ⟨right_extent (shift_tiled (normalize423 a) d) b,rfl⟩⟩
  exact ⟨d,.inr ⟨right_extent (reverse_tiled (normalize423 a) d) b,rfl⟩⟩

/-- Both external rejection families remain explicit parameters. -/
theorem origins_from_tiling (a : Dissection423 L K)
    (ex : Rejects (Rechart L) Block.trapezoids (fun M => Trap M 5 1 0))
    (eg : Rejects (Rechart L) Block.rejected (fun M => GridH M 4)) :
    ∃ M u, AtOffset L M u ∧ GridH M 4 ∧ u ∈ [16,31,46,61,65,69,73,77] := by
  obtain ⟨_,_,data⟩ := boundary_data a
  obtain ⟨M,_,_,p,q,_,_,own,til,_,_,_,_,_,grid,mem⟩ := origins_from_boundary data ex eg
  exact ⟨M,4*p+15*q,offset a own til,grid,mem⟩

end Forced
