import Rigidity

namespace Seam
open Lean.Grind Rows
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
attribute [local instance] Semiring.natCast
variable {k : Nat} {T U : Tile R} {p : Point R}

/-- The actual two families of cells, enumerated by horizontal position. -/
def gridList (R : Type) [Field R] (k : Nat) : List (Tile R) :=
  (List.range k).flatMap fun i =>
    ((List.range (k-i)).map fun (j : Nat) => direct (i:R) (j:R)) ++
    ((List.range (k-i-1)).map fun (j : Nat) => inverse (i:R) (j:R))

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem gridList_mem : T ∈ gridList R k ↔ Grid k T := by
  simp only [gridList,List.mem_flatMap,List.mem_range,List.mem_append,List.mem_map,Grid]
  constructor
  · rintro ⟨i,_,⟨j,h,rfl⟩|⟨j,h,rfl⟩⟩
    · exact ⟨i,j,.inl ⟨by omega,rfl⟩⟩
    · exact ⟨i,j,.inr ⟨by omega,rfl⟩⟩
  · rintro ⟨i,j,⟨h,rfl⟩|⟨h,rfl⟩⟩
    · exact ⟨i,by omega,.inl ⟨j,by omega,rfl⟩⟩
    · exact ⟨i,by omega,.inr ⟨j,by omega,rfl⟩⟩

theorem grid_contained (a : Grid k T) (h : Closed T p) : Delta (k:R) p := by
  have up {i j : Nat} (le : i+j+1 ≤ k) : (i:R)+(j:R)+1 ≤ (k:R) := by
    rw [← Semiring.natCast_add,← Semiring.natCast_succ]
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · rw [eq]; exact Std.le_refl _
    exact Std.le_of_lt (cast_less lt)
  obtain ⟨i,j,c⟩ := a
  have := OrderedRing.natCast_nonneg (R:=R) (a:=i)
  have := OrderedRing.natCast_nonneg (R:=R) (a:=j)
  rcases c with ⟨lt,rfl⟩|⟨lt,rfl⟩
  · have := up (i:=i) (j:=j) lt
    simp only [Closed,direct,List.forall_mem_cons,val] at h;unfold Delta;grind
  · have b := up (i:=i+1) (j:=j) (by omega)
    rw [Semiring.natCast_succ] at b
    simp only [Closed,inverse,List.forall_mem_cons,val] at h;unfold Delta;grind

theorem strict_cell {i j : Nat}
    (a : T = direct (i:R) (j:R) ∨ T = inverse (i:R) (j:R)) (h : Inside T p) :
    (i:R) < p.1 ∧ p.1 < (i:R)+1 ∧ (j:R) < p.2 ∧ p.2 < (j:R)+1 := by
  rcases a with rfl|rfl <;>
    simp only [Inside,direct,inverse,List.forall_mem_cons,val] at h <;> grind

theorem index_unique {x : R} {i j : Nat}
    (a : (i:R) < x) (b : x < (i:R)+1) (c : (j:R) < x) (e : x < (j:R)+1) :
    i = j := by
  rw [← Semiring.natCast_succ] at b e
  have h := index_lt (Std.lt_trans a e)
  have k := index_lt (Std.lt_trans c b)
  omega

theorem grid_packing : Packing (gridList R k) := by
  intro T lt U lu p a b
  obtain ⟨i,j,ct⟩ := gridList_mem.mp lt
  obtain ⟨m,n,cu⟩ := gridList_mem.mp lu
  have ⟨xi,ix,yj,jy⟩ := strict_cell (i:=i) (j:=j) (by grind) a
  have ⟨xm,mx,yn,ny⟩ := strict_cell (i:=m) (j:=n) (by grind) b
  have em := index_unique xi ix xm mx
  have en := index_unique yj jy yn ny
  subst m; subst n
  rcases ct with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rcases cu with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
    simp only [Inside,direct,inverse,List.forall_mem_cons,val] at a b <;> grind

theorem grid_inner (x : 0 ≤ p.1) (y : 0 ≤ p.2) (room : p.1+p.2 < (k:R)) :
    ∃ T ∈ gridList R k, Closed T p := by
  have closed (V : Tile R) (near : Soon fun t => Inside V (move p (1,1) t)) :
      Closed V p := by
    intro l hl
    exact limit (b:=slope l (1,1)) (near.often.mono fun t ht => by
      rw [← travel];exact Std.le_of_lt (ht l hl))
  obtain ⟨i,j,⟨lt,hit⟩|⟨lt,hit⟩⟩ := grid_hit x y room
  · exact ⟨_,gridList_mem.mpr ⟨i,j,.inl ⟨lt,rfl⟩⟩,closed _ hit⟩
  · exact ⟨_,gridList_mem.mpr ⟨i,j,.inr ⟨lt,rfl⟩⟩,closed _ hit⟩

/-- Approach every point radially from the region x+y<k.
    Finiteness lets one closed tile persist along a subsequence. -/
theorem grid_cover (pos : 0 < k) (p : Point R) (h : Delta (k:R) p) :
    ∃ T ∈ gridList R k, Closed T p := by
  let v : Point R := (-p.1,-p.2)
  obtain ⟨x,y,b⟩ := h
  have near : Soon fun t => ∃ T ∈ gridList R k, Closed T (move p v t) := by
    refine ⟨1, OrderedRing.zero_lt_one, fun t ht small => ?_⟩
    have le : 0 ≤ 1-t := by grind
    have x0 := OrderedRing.mul_nonneg x le
    have y0 := OrderedRing.mul_nonneg y le
    have gap := OrderedRing.mul_nonneg (show 0 ≤ (k:R)-(p.1+p.2) by grind) le
    have tk := OrderedRing.mul_pos (cast_pos (R:=R) pos) ht
    apply grid_inner <;> simp only [move,v] <;> grind
  obtain ⟨V,lv,occurs⟩ := one_recurs (gridList R k)
    (fun V t => Closed V (move p v t)) near.often
  refine ⟨V,lv,?_⟩
  intro l hl
  exact limit (b:=slope l v) (occurs.mono fun t ht => by rw [← travel];exact ht l hl)

theorem grid_dissection (d : Lengths) (pos : 0 < k) :
    Dissection d (gridList R k) k :=
  ⟨fun _ lt => grid_shape d (gridList_mem.mp lt),
   fun _ lt _ h => grid_contained (gridList_mem.mp lt) h,grid_cover pos,grid_packing⟩

theorem fixed_endpoint :
    Dissection fixed (gridList R 4) 4 ∧ GeometricGrid (gridList R 4) 4 := by
  have exampleGrid := grid_dissection (R:=R) fixed (show 0 < 4 by decide)
  exact ⟨exampleGrid,fixed_rigidity exampleGrid (by decide)⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem gridList_length (k : Nat) : (gridList R k).length = k^2 := by
  induction k with
  | zero => simp [gridList]
  | succ k ih =>
    simp only [gridList,List.length_flatMap,List.length_append,List.length_map,
      List.length_range] at ih ⊢
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [ih]
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega

#print axioms gridList_mem
#print axioms grid_contained
#print axioms strict_cell
#print axioms index_unique
#print axioms grid_packing
#print axioms grid_inner
#print axioms grid_cover
#print axioms grid_dissection
#print axioms fixed_endpoint
#print axioms gridList_length

end Seam
