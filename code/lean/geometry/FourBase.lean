import LegCuts
import GridClause

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}

/-- The certified grid occupies four complete length-16 edges of the base. -/
theorem four_breaks (til : Tiled L U K) (patch : GridH L 4) :
    BreakAt L 0 ∧ BreakAt L 4 ∧ 4 ≤ K ∧
    ∀ x : R, BreakAt L x → 0 < x → x < 4 → x=1 ∨ x=2 ∨ x=3 := by
  have mem (i : Nat) (hi : i<4) : direct (i:R) 0 ∈ L := by
    simpa only [Semiring.natCast_zero] using patch.1 i 0 (by decide) hi
  have m0 : direct (0:R) 0 ∈ L := by simpa only [Semiring.natCast_zero] using mem 0 (by decide)
  have m3 : direct (3:R) 0 ∈ L := by
    rw [show (3:R)=((3:Nat):R) by grind];exact mem 3 (by decide)
  have endmark := (direct_marks (3:R) 0).cycle
  rw [show (3:R)+1=4 by grind] at endmark
  refine ⟨vertex_break (ground_base til) m0 (direct_marks _ _),
    vertex_break (ground_base til) m3 endmark,?_,?_⟩
  · have := (til.inside _ m3 _ endmark.cycle.cycle.closed_second).2.1;grind
  intro s cut pos hi
  have avoid (i : Nat) (li : i<4) (lo : (i:R)<s) (lt : s<(i:R)+1) : False := by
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
  grind

theorem four_base_cuts (til : Tiled L (u:R) K) (patch : GridH L 4)
    (lt : T ∈ L) (m : Marked T f g h p q w) :
    p.2 = 0 → ∃ n : Int, (n:R)=(u:R)+16*p.1 ∧
    ((n ≤ u ∧ LengthSum n ∧ LengthSum (u-n)) ∨
     ((u:Int)+64 ≤ n ∧ LengthSum (n-u-64) ∧ LengthSum (141-n)) ∨
     (∃ i : Int, 0 < i ∧ i < 4 ∧ n = (u:Int)+16*i)) := by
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
  obtain ⟨b,e,bound,steps⟩ := four_breaks til patch
  have cut := vertex_break (ground_base til) lt m
  by_cases small : s ≤ 0
  · obtain ⟨n,en,len⟩ := measure_base til (by grind) (by grind) (by grind) l cut
    obtain ⟨j,ej,sum⟩ := measure_base til (by grind) small (by grind) cut b
    have ne : 0 ≤ (u:Int)-n := int_nonneg (R:=R) (by
      rw [Ring.intCast_sub,Ring.intCast_natCast];grind)
    have same : (u:Int)-n=j := int_equal (R:=R) (by
      rw [Ring.intCast_sub,Ring.intCast_natCast];grind)
    exact ⟨n,by grind,.inl ⟨by omega,len,same.symm ▸ sum⟩⟩
  by_cases large : 4 ≤ s
  · obtain ⟨n,en,len⟩ := measure_base til (by grind) (by grind) (by grind) l cut
    obtain ⟨j,ej,sum⟩ := measure_base til (by grind) large (by grind) e cut
    obtain ⟨k,ek,last⟩ := measure_base til (by grind) (by grind) (by grind) cut r
    have ne : 0 ≤ n-u-64 := int_nonneg (R:=R) (by
      simp only [Ring.intCast_sub,Ring.intCast_natCast];grind)
    have same : n-u-64=j := int_equal (R:=R) (by
      simp only [Ring.intCast_sub,Ring.intCast_natCast];grind)
    have rest : 141-n=k := int_equal (R:=R) (by rw [Ring.intCast_sub];grind)
    exact ⟨n,by grind,.inr (.inl ⟨by omega,same.symm ▸ sum,rest.symm ▸ last⟩)⟩
  rcases steps s cut (by grind) (by grind) with rfl|rfl|rfl
  · refine ⟨(u:Int)+16*1,?_,.inr (.inr ⟨1,by decide,by decide,rfl⟩)⟩
    rw [Ring.intCast_add,Ring.intCast_natCast,Ring.intCast_mul];grind
  · refine ⟨(u:Int)+16*2,?_,.inr (.inr ⟨2,by decide,by decide,rfl⟩)⟩
    rw [Ring.intCast_add,Ring.intCast_natCast,Ring.intCast_mul];grind
  · refine ⟨(u:Int)+16*3,?_,.inr (.inr ⟨3,by decide,by decide,rfl⟩)⟩
    rw [Ring.intCast_add,Ring.intCast_natCast,Ring.intCast_mul];grind

end Trace423
