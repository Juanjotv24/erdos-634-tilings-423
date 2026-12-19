import LegFrame

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
def Foot (U K : R) (c : FrameMap R) : Prop :=
  (∀ p, Target U K p → 0 ≤ (c.new p).2 ∧
    ((c.new p).2=0 → 0 ≤ (c.new p).1 ∧ (c.new p).1 ≤ 12)) ∧
  (∀ s : R, 0 ≤ s → s ≤ 12 → Target U K (c.old (s,0)))

theorem leg_foot {d : R} (e : 64*d=1) (base : U+16*K=141) :
    Foot U K (legMap K d e) := by
  constructor
  · intro p h
    simp only [legMap,Target] at *
    constructor
    · grind
    intro z
    have eq : 4*(d*(16*p.2-209*(K-p.1-p.2)))=p.2 := by grind
    grind
  intro s lo hi
  simp only [legMap,Target];grind

theorem flip_foot {c : FrameMap R} {J : R} (eq : 16*J=141)
    (base : U+16*K=141) (leg : Foot 0 J c) :
    Foot U K (c.after (baseReverse K)) := by
  have e := skew_eq R
  have dom (p : Point R) : Target U K p ↔ Target 0 J ((baseReverse K).new p) := by
    have mult : 256*(skew R*p.2)=465*p.2 := by grind
    simp only [Target,baseReverse]
    constructor <;> intro H <;> grind
  constructor
  · exact fun p hp => leg.1 _ ((dom p).mp hp)
  intro s lo hi
  apply (dom _).mpr
  change Target 0 J ((baseReverse K).new ((baseReverse K).old (c.old (s,0))))
  rw [Change.rev];exact leg.2 s lo hi

theorem foot_cut {c : FrameMap R} (til : Tiled L U K) (foot : Foot U K c)
    (lt : T ∈ L) (m : Marked T f g h p q w) (z : (c.new p).2=0)
    (eq : 16*(c.new p).1=4*p.2) :
    ∃ n : Int, (n:R)=4*p.2 ∧ LengthSum n ∧ LengthSum (192-n) := by
  let M := L.map c.raw
  have bounds (V : Tile R) (lv : V ∈ M) (r : Point R) (cl : Closed V r) :
      0 ≤ r.2 ∧ (r.2=0 → 0 ≤ r.1 ∧ r.1 ≤ 12) := by
    obtain ⟨A,la,rfl⟩ := List.mem_map.mp lv
    have b := foot.1 _ (til.inside A la _ ((c.region _ _).1.mp cl))
    rw [c.rev] at b;exact b
  have a : Ground M := by
    refine ⟨?_,c.packing til.pack,fun V lv r cl => (bounds V lv r cl).1⟩
    intro V lv
    obtain ⟨A,la,rfl⟩ := List.mem_map.mp lv
    exact c.shape (til.shape _ la)
  have cover : GapFree M 0 12 := by
    intro s lo hi
    obtain ⟨A,la,cl⟩ := til.cover _ (foot.2 s lo hi)
    exact ⟨_,List.mem_map.mpr ⟨A,la,rfl⟩,(c.region _ _).1.mpr cl⟩
  have start : BreakAt M 0 := by
    rintro ⟨V,lv,⟨l,_,_,_,neg,_,_,cl,_⟩,_⟩
    have := bounds V lv _ cl
    simp only [move,horizontal] at this;grind
  have stop : BreakAt M 12 := by
    rintro ⟨V,lv,⟨_,r,_,_,_,pos,_,_,cl,_⟩,_⟩
    have := bounds V lv _ cl
    simp only [move,horizontal] at this;grind
  obtain ⟨lo,hi⟩ := (foot.1 _ (til.inside _ lt _ m.cycle.cycle.closed_second)).2 z
  have cm := c.marked m
  rw [show c.new p = ((c.new p).1,0) from Prod.ext rfl z] at cm
  have cut := vertex_break a (List.mem_map.mpr ⟨T,lt,rfl⟩) cm
  obtain ⟨n,en,len⟩ := measure a 192 (fun s l h => cover s l (by grind)) lo (by grind) start cut
  obtain ⟨j,ej,sum⟩ := measure a 192 (fun s l h => cover s (by grind) h) hi (by grind) cut stop
  have same : 192-n=j := int_equal (R:=R) (by rw [Ring.intCast_sub];grind)
  exact ⟨n,by grind,len,same.symm ▸ sum⟩

theorem boundary_cuts (til : Tiled L (u:R) K) (trap : Trap L 5 1 0) :
    BoundaryCuts L u K := by
  intro T lt f g h p q w m
  refine ⟨base_cuts til trap.1 lt m,?_⟩
  let d := (64:R)⁻¹
  have e : 64*d=1 := Field.mul_inv_cancel (by grind)
  have size := til.base
  rintro (le|ri)
  · let J := 564*d
    have eq : 16*J=141 := by unfold J;grind
    have ff := flip_foot eq size (leg_foot e (show 0+16*J=141 by grind))
    have mult : 256*(skew R*p.2)=465*p.2 := by have := skew_eq R;grind
    have b : J-(K-p.1-skew R*p.2)-p.2=0 := by grind
    apply foot_cut til ff lt m
    all_goals simp only [FrameMap.after,baseReverse,legMap,b];grind
  apply foot_cut til (leg_foot e size) lt m
  all_goals simp only [legMap];grind

end Trace423
