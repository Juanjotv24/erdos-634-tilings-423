import FloorCuts

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem ground_base (til : Tiled L U K) : Ground L :=
  ⟨til.shape,til.pack,fun T lt p cl => (til.inside T lt p cl).1⟩

theorem measure_base (til : Tiled L U K) (lo : 0 ≤ U+16*x) (le : x ≤ y) (hi : y ≤ K)
    (start : BreakAt L x) (stop : BreakAt L y) : SpanOK x y := by
  have eq := til.base
  refine measure (ground_base til) 141 ?_ le (by grind) start stop
  intro s l h
  exact til.cover _ (by unfold Target;grind)

theorem base_ends (til : Tiled L U K) (lo : U+16*x=0) :
    BreakAt L x ∧ BreakAt L K := by
  constructor
  · rintro ⟨T,lt,⟨l,_,_,_,neg,_,_,left,_⟩,_⟩
    have := (til.inside T lt _ left).2.2
    simp only [move,horizontal] at this;grind
  rintro ⟨T,lt,⟨_,r,_,_,_,pos,_,_,right,_⟩,_⟩
  have := (til.inside T lt _ right).2.1
  simp only [move,horizontal] at this;grind

theorem grid_base (til : Tiled L U K) (patch : Patch L 5 1) :
    BreakAt L 0 ∧ BreakAt L 5 ∧ 5 ≤ K ∧
    ∀ x : R, BreakAt L x → 0 < x → x < 5 → x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by
  have mem (i : Nat) (hi : i<5) : direct (i:R) 0 ∈ L := by
    simpa only [Semiring.natCast_zero] using patch.1 i 0 (by decide) hi
  have m0 : direct (0:R) 0 ∈ L := by simpa only [Semiring.natCast_zero] using mem 0 (by decide)
  have m4 : direct (4:R) 0 ∈ L := by
    rw [show (4:R)=((4:Nat):R) by grind];exact mem 4 (by decide)
  have endmark := (direct_marks (4:R) 0).cycle
  rw [show (4:R)+1=5 by grind] at endmark
  refine ⟨vertex_break (ground_base til) m0 (direct_marks _ _),
    vertex_break (ground_base til) m4 endmark,?_,?_⟩
  · have := (til.inside _ m4 _ endmark.cycle.cycle.closed_second).2.1;grind
  intro s cut pos hi
  have avoid (i : Nat) (li : i<5) (lo : (i:R)<s) (lt : s<(i:R)+1) : False := by
    have inside : Through L (s,0) horizontal := by
      refine ⟨_,mem i li,?_,⟨0,1,-0⟩,by simp [direct],by simp [val];grind⟩
      obtain ⟨t,pt,sm⟩ := smaller (show 0<(i:R)+1-s by grind)
      refine ⟨(i:R)-s,(i:R)+1-s,0,t,by grind,by grind,pt,?_,?_,?_⟩
      all_goals simp only [Closed,Inside,direct,List.forall_mem_cons,List.not_mem_nil,
        val,move,up,horizontal];grind
    exact cut inside
  have h0 := avoid 0 (by decide)
  have h1 := avoid 1 (by decide)
  have h2 := avoid 2 (by decide)
  have h3 := avoid 3 (by decide)
  have h4 := avoid 4 (by decide)
  grind

theorem base_cuts (til : Tiled L (u:R) K) (patch : Patch L 5 1)
    (lt : T ∈ L) (m : Marked T f g h p q w) :
    p.2 = 0 → ∃ n : Int, (n:R)=(u:R)+16*p.1 ∧
    ((n ≤ u ∧ LengthSum n ∧ LengthSum (u-n)) ∨
     ((u:Int)+80 ≤ n ∧ LengthSum (n-u-80) ∧ LengthSum (141-n)) ∨
     (∃ i : Int, 0 < i ∧ i < 5 ∧ n = (u:Int)+16*i)) := by
  rcases p with ⟨s,v⟩
  intro z
  change v=0 at z
  subst v
  have eq := til.base
  obtain ⟨_,hi,lo⟩ := til.inside T lt _ m.cycle.cycle.closed_second
  dsimp only at hi lo ⊢
  let left := -(u:R)*(F R).db
  have el : (u:R)+16*left=0 := by
    have := scale16 R;unfold left;grind
  obtain ⟨l,r⟩ := base_ends til el
  obtain ⟨b,e,bound,steps⟩ := grid_base til patch
  have cut := vertex_break (ground_base til) lt m
  by_cases small : s ≤ 0
  · obtain ⟨n,en,len⟩ := measure_base til (by grind) (by grind) (by grind) l cut
    obtain ⟨j,ej,sum⟩ := measure_base til (by grind) small (by grind) cut b
    have ne : 0 ≤ (u:Int)-n := int_nonneg (R:=R) (by
      rw [Ring.intCast_sub,Ring.intCast_natCast];grind)
    have same : (u:Int)-n=j := int_equal (R:=R) (by
      rw [Ring.intCast_sub,Ring.intCast_natCast];grind)
    exact ⟨n,by grind,.inl ⟨by omega,len,same.symm ▸ sum⟩⟩
  by_cases large : 5 ≤ s
  · obtain ⟨n,en,len⟩ := measure_base til (by grind) (by grind) (by grind) l cut
    obtain ⟨j,ej,sum⟩ := measure_base til (by grind) large (by grind) e cut
    obtain ⟨k,ek,last⟩ := measure_base til (by grind) (by grind) (by grind) cut r
    have ne : 0 ≤ n-u-80 := int_nonneg (R:=R) (by
      simp only [Ring.intCast_sub,Ring.intCast_natCast];grind)
    have same : n-u-80=j := int_equal (R:=R) (by
      simp only [Ring.intCast_sub,Ring.intCast_natCast];grind)
    have rest : 141-n=k := int_equal (R:=R) (by rw [Ring.intCast_sub];grind)
    exact ⟨n,by grind,.inr (.inl ⟨by omega,same.symm ▸ sum,rest.symm ▸ last⟩)⟩
  rcases steps s cut (by grind) (by grind) with rfl|rfl|rfl|rfl
  · refine ⟨(u:Int)+16*1,?_,.inr (.inr ⟨1,by decide,by decide,rfl⟩)⟩
    rw [Ring.intCast_add,Ring.intCast_natCast,Ring.intCast_mul];grind
  · refine ⟨(u:Int)+16*2,?_,.inr (.inr ⟨2,by decide,by decide,rfl⟩)⟩
    rw [Ring.intCast_add,Ring.intCast_natCast,Ring.intCast_mul];grind
  · refine ⟨(u:Int)+16*3,?_,.inr (.inr ⟨3,by decide,by decide,rfl⟩)⟩
    rw [Ring.intCast_add,Ring.intCast_natCast,Ring.intCast_mul];grind
  · refine ⟨(u:Int)+16*4,?_,.inr (.inr ⟨4,by decide,by decide,rfl⟩)⟩
    rw [Ring.intCast_add,Ring.intCast_natCast,Ring.intCast_mul];grind

end Trace423
