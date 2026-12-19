import ConcreteRows

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {F : Frame R d} {k : Nat}

theorem cell_index {x : R} (hx : 0 ≤ x) (lt : x < (k:R)) :
    ∃ i : Nat, i < k ∧ (i:R) ≤ x ∧ x < (i:R)+1 := by
  induction k with
  | zero =>
    rw [Semiring.natCast_zero] at lt
    grind
  | succ n ih =>
    rw [Semiring.natCast_succ] at lt
    by_cases small : x < (n:R)
    · obtain ⟨i,hi,lo,up⟩ := ih small
      exact ⟨i,by omega,lo,up⟩
    exact ⟨n,by omega,by grind,lt⟩

theorem index_lt {i k : Nat} (h : (i:R) < (k:R)) : i < k := by
  by_cases eq : i = k
  · subst i; grind
  by_cases less : i < k
  · exact less
  have := cast_less (R:=R) (show k < i by omega)
  grind

/-- Perturbing towards the upper right deals with all grid vertices
    and edges, including points exactly on the sloping diagonal. -/
theorem grid_hit {p : Point R} (x : 0 ≤ p.1) (y : 0 ≤ p.2)
    (room : p.1+p.2 < (k:R)) :
    ∃ i j : Nat, (i+j < k ∧
        Soon fun s => Inside (direct (i:R) (j:R)) (move p (1,1) s)) ∨
      (i+j+1 < k ∧
        Soon fun s => Inside (inverse (i:R) (j:R)) (move p (1,1) s)) := by
  obtain ⟨i,_,li,ui⟩ := cell_index x (by grind : p.1 < (k:R))
  obtain ⟨j,_,lj,uj⟩ := cell_index y (by grind : p.2 < (k:R))
  refine ⟨i,j,?_⟩
  by_cases low : p.1+p.2 < (i:R)+(j:R)+1
  · left
    refine ⟨index_lt (R:=R) (by rw [Semiring.natCast_add];grind),?_⟩
    apply eventually_all (direct (i:R) (j:R))
      (fun f s => 0 < val f (move p (1,1) s))
    intro f hf
    simp only [direct,List.mem_cons,List.not_mem_nil] at hf
    rcases hf with rfl|rfl|rfl|no
    · exact ⟨1, OrderedRing.zero_lt_one, fun _ hs _ => by simp only [val,move]; grind⟩
    · exact ⟨1, OrderedRing.zero_lt_one, fun _ hs _ => by simp only [val,move]; grind⟩
    · simp only [travel]
      exact affine_pos _ (by simp only [val]; grind)
    · contradiction
  · right
    refine ⟨index_lt (R:=R) (by rw [Semiring.natCast_succ,Semiring.natCast_add]; grind),?_⟩
    apply eventually_all (inverse (i:R) (j:R))
      (fun f s => 0 < val f (move p (1,1) s))
    intro f hf
    simp only [inverse,List.mem_cons,List.not_mem_nil] at hf
    rcases hf with rfl|rfl|rfl|no
    · simp only [travel]
      exact affine_pos _ (by simp only [val]; grind)
    · simp only [travel]
      exact affine_pos _ (by simp only [val]; grind)
    · exact ⟨1, OrderedRing.zero_lt_one, fun _ hs _ => by simp only [val,move]; grind⟩
    · contradiction

def Grid (k : Nat) (T : Tile R) :=
  ∃ i j : Nat, (i+j < k ∧ T = direct (i:R) (j:R)) ∨
    (i+j+1 < k ∧ T = inverse (i:R) (j:R))

theorem exhaust (t : Tiling L (k:R)) (present : ∀ T, Grid k T → T ∈ L)
    {T : Tile R} (lt : T ∈ L) {p : Point R} (inside : Inside T p) : Grid k T := by
  have near := inside.tiny (1,1)
  have here := t.inside T lt p (fun f hf => Std.le_of_lt (inside f hf))
  have room : p.1+p.2 < (k:R) := by
    obtain ⟨s,hs,ok⟩ := near.sample
    have := (t.inside T lt _ (fun f hf => Std.le_of_lt (ok f hf))).2.2
    simp only [move] at this
    grind
  obtain ⟨i,j,hit⟩ := grid_hit here.1 here.2.1 room
  have identify : ∀ U, Grid k U → (Soon fun s => Inside U (move p (1,1) s)) → T = U := by
    intro U gu hu
    obtain ⟨_,_,a,b⟩ := (near.both hu).sample
    exact t.pack T lt U (present U gu) _ a b
  rcases hit with ⟨bound,h⟩|⟨bound,h⟩
  · exact ⟨i,j,.inl ⟨bound,identify _ ⟨i,j,.inl ⟨bound,rfl⟩⟩ h⟩⟩
  · exact ⟨i,j,.inr ⟨bound,identify _ ⟨i,j,.inr ⟨bound,rfl⟩⟩ h⟩⟩

theorem conditional_grid (sh : Short d) (pa : 0 < d.a) (t : Tiling L (k:R))
    (h : Rules F L k) (caps : Caps d (diagram F L k) k) (bound : k ≤ d.f)
    (solid : ∀ T ∈ L, ∃ p, Inside T p) (T : Tile R) : T ∈ L ↔ Grid k T := by
  have present : ∀ U, Grid k U → U ∈ L := by
    rintro U ⟨i,j,⟨lt,rfl⟩|⟨lt,rfl⟩⟩
    · exact (placements sh pa t h caps bound j i (by omega)).1
    · exact (placements sh pa t h caps bound j i (by omega)).2 (by omega)
  refine ⟨fun lt => ?_,present T⟩
  obtain ⟨_,inside⟩ := solid T lt
  exact exhaust t present lt inside

end Seam
