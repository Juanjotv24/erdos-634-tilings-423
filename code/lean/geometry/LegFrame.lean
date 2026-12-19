import BaseCuts

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
structure FrameMap (R : Type) [Field R] where
  old : Point R → Point R
  new : Point R → Point R
  face : Face R → Face R
  inv : ∀ p, old (new p) = p
  rev : ∀ p, new (old p) = p
  metric : ∀ p q, distance2 tileSize (new p) (new q) = distance2 tileSize p q
  eval : ∀ f p, val (face f) p = val f (old p)

namespace FrameMap
variable (c : FrameMap R)
def raw (T : Tile R) := T.map c.face

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem marked (m : Marked T f g h p q w) :
    Marked (c.raw T) (c.face f) (c.face g) (c.face h) (c.new p) (c.new q) (c.new w) := by
  constructor
  · intro l;simp only [raw,List.mem_map,m.faces];grind
  · simp only [c.eval,c.inv];exact m.first
  · simp only [c.eval,c.inv];exact m.second
  · simp only [c.eval,c.inv];exact m.third

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem shape (sh : Shape tileSize T) : Shape tileSize (c.raw T) := by
  obtain ⟨_,_,_,_,_,_,m,ha,hb,hc⟩ := sh
  refine ⟨_,_,_,_,_,_,c.marked m,?_,?_,?_⟩ <;> rw [c.metric] <;> assumption

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem region (T : Tile R) (q : Point R) :
    (Closed (c.raw T) q ↔ Closed T (c.old q)) ∧ (Inside (c.raw T) q ↔ Inside T (c.old q)) := by
  simp only [Closed,Inside,raw,List.forall_mem_map,c.eval]
  exact ⟨True.intro,True.intro⟩

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem packing (pack : Packing L) : Packing (L.map c.raw) := by
  intro V lv W lw p i j
  obtain ⟨A,la,rfl⟩ := List.mem_map.mp lv
  obtain ⟨B,lb,rfl⟩ := List.mem_map.mp lw
  rw [pack A la B lb _ ((c.region _ _).2.mp i) ((c.region _ _).2.mp j)]

def after (b : Change R) : FrameMap R where
  old p := b.old (c.old p)
  new p := c.new (b.new p)
  face f := c.face (b.face f)
  inv p := by rw [c.inv,b.inv]
  rev p := by rw [b.rev,c.rev]
  metric p q := by rw [c.metric,b.metric]
  eval f p := by rw [c.eval,b.eval]

end FrameMap

def legMap (K d : R) (e : 64*d=1) : FrameMap R where
  old p := (K-4*p.1-225*d*p.2,4*p.1+209*d*p.2)
  new p := (d*(16*p.2-209*(K-p.1-p.2)),4*(K-p.1-p.2))
  face f := ⟨4*(f.y-f.x),d*(209*f.y-225*f.x),f.z+K*f.x⟩
  inv p := by cases p;simp only [Prod.mk.injEq];grind
  rev p := by cases p;simp only [Prod.mk.injEq];grind
  metric p q := by rw [translated,translated];unfold sq;grind
  eval f p := by unfold val;grind

end Trace423
