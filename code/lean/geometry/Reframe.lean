import EdgeTransport

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

/-- An isometric change of base chart, mapping new coordinates to old. -/
structure Change (R : Type) [Field R] where
  old : Point R → Point R
  new : Point R → Point R
  face : Face R → Face R
  y : ∀ p, (new p).2 = p.2
  inv : ∀ p, old (new p) = p
  rev : ∀ p, new (old p) = p
  metric : ∀ p q, distance2 tileSize (new p) (new q) = distance2 tileSize p q
  eval : ∀ f p, val (face f) p = val f (old p)

namespace Change
variable (c : Change R) {V J : R}
def raw (T : Tile R) := T.map c.face
noncomputable def chart (L : List (Tile R)) := normalized (L.map c.raw)

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem region (T : Tile R) (q : Point R) :
    (Closed (c.raw T) q ↔ Closed T (c.old q)) ∧ (Inside (c.raw T) q ↔ Inside T (c.old q)) := by
  simp only [Closed,Inside,raw,List.forall_mem_map,c.eval]
  exact ⟨True.intro,True.intro⟩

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
theorem mem (lt : T ∈ L) : rewriteTile (c.raw T) ∈ c.chart L :=
  List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨T,lt,rfl⟩,rfl⟩

theorem tiled (a : Tiled L U K) (dim : V+16*J=141)
    (dom : ∀ p, Target V J p ↔ Target U K (c.old p)) : Tiled (c.chart L) V J := by
  refine ⟨?_,normalized_canonical _,?_,dim,?_,?_⟩
  · intro W hw
    obtain ⟨_,lv,rfl⟩ := List.mem_map.mp hw
    obtain ⟨D,ld,rfl⟩ := List.mem_map.mp lv
    exact normalized_shape (c.shape (a.shape D ld))
  · intro W hw X hx q i j
    obtain ⟨_,lv,rfl⟩ := List.mem_map.mp hw
    obtain ⟨D,ld,rfl⟩ := List.mem_map.mp lv
    obtain ⟨_,lu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨E,le,rfl⟩ := List.mem_map.mp lu
    have eq := a.pack D ld E le (c.old q)
      ((c.region _ _).2.mp (((rewrite_spec _).1.2 _).mpr i))
      ((c.region _ _).2.mp (((rewrite_spec _).1.2 _).mpr j))
    rw [eq]
  · intro W hw q cl
    obtain ⟨_,lv,rfl⟩ := List.mem_map.mp hw
    obtain ⟨D,ld,rfl⟩ := List.mem_map.mp lv
    exact (dom q).mpr (a.inside _ ld _ ((c.region _ _).1.mp (((rewrite_spec _).1.1 q).mpr cl)))
  intro q hq
  obtain ⟨T,lt,cl⟩ := a.cover _ ((dom q).mp hq)
  exact ⟨_,c.mem lt,((rewrite_spec _).1.1 _).mp ((c.region _ _).1.mpr cl)⟩

theorem display (a : Tiled L 0 K) (lt : T ∈ L) {m : Letter}
    (mark : Marked T f g h w q p) (sizes : Sizes tileSize p q w)
    (pos : 0 < t) (high : 0 < w.2)
    (ep : c.new p=linePoint R i) (eq : c.new q=move (linePoint R i) horizontal t)
    (len : 16*t=(m.width:R)) (opp : distance2 tileSize q w=(m.opposite:R)) :
    Displays (c.chart L) i m := by
  have sh := c.shape (a.shape _ lt)
  have sz : Sizes tileSize (c.new p) (c.new q) (c.new w) := by
    simp only [Sizes,c.metric];exact sizes
  have mm := c.marked mark
  rw [ep,eq] at mm sz
  have side := at_marked sh mm sz pos (by rw [c.y];exact high)
  have low (p : Point R) (cl : Closed (c.raw T) p) : 0 ≤ p.2 := by
    have h := (a.inside _ lt _ ((c.region _ _).1.mp cl)).1
    rw [← c.y (c.old p),c.rev] at h;exact h
  obtain ⟨f,g,h,d⟩ := base_normal sh rfl low side
  exact ⟨_,c.mem lt,_,_,_,_,_,d,len,by rw [← eq,c.metric,opp]⟩
end Change

end Forced
