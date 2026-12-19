import ThirdVertex

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}

/-- A convention on the *encoding* of tiles already present at
    specified vertices. Neither field asserts existence of a placement. -/
structure Canonical (L : List (Tile R)) : Prop where
  lower : ∀ {T} {f g h : Face R} {x y : R}, T ∈ L →
    Marked T f g h (x,y+1) (x+1,y) (x,y) → T = direct x y
  upper : ∀ {T} {f g h : Face R} {x y : R}, T ∈ L →
    Marked T f g h (x+1,y+1) (x,y+1) (x+1,y) → T = inverse x y

/-- At the shared bottom point the reflected candidate enters
    the preceding tile strictly. The proof uses a small positive
    displacement towards its upper vertex. -/
theorem excludes_left (pack : Packing L) (lt : T ∈ L) (sh : Shape d T)
    (left : direct (p.1-1) p.2 ∈ L) (base : Full T p horizontal 1)
    (top : Closed T w) (height : w.2 = p.2+1) (bad : w.1+1 < p.1) : False := by
  have room := affine_pos (w.1-p.1) (OrderedRing.zero_lt_one (R:=R))
  have small : Soon fun t : R => t < 1 := ⟨1,OrderedRing.zero_lt_one,fun _ _ h => h⟩
  obtain ⟨t,ht,ok,tiny⟩ := (room.both small).sample
  have closed := closed_blend base.left top ht tiny
  have pos := OrderedRing.mul_pos ht (show 0 < p.1-w.1-1 by grind)
  have inside : Inside (direct (p.1-1) p.2) (blend p w t) := by
    simp only [Inside,direct,List.forall_mem_cons,val,blend,height]
    grind
  have eq := touch pack lt left sh closed inside
  have outside := base.right
  rw [eq] at outside
  simp only [Closed,direct,List.forall_mem_cons,val,move,horizontal] at outside
  have := OrderedRing.zero_lt_one (R:=R)
  grind

/-- No coordinate normalization is used to locate the three vertices. -/
theorem orient_side (geo : Geometry R d) (tiles : Dissection d L k)
    (lt : T ∈ L) (side : Full T p horizontal 1)
    (cut : ¬ Through L p horizontal)
    (before : p.1 = 0 ∨ direct (p.1-1) p.2 ∈ L) :
    ∃ f g h, Marked T f g h (p.1,p.2+1) (p.1+1,p.2) p := by
  have reg := tiles.tiling.regular (v:=horizontal) (.inl rfl)
  have start := Rim.endpoint reg lt (full_rim side) cut
  obtain ⟨t,w,f,g,h,a⟩ := at_start (tiles.shape T lt) (.inl rfl) start
  have eq := same_end a.full side
  subst t
  have closed := a.marked.cycle.cycle.closed_second
  obtain ⟨height,good|bad⟩ := third_vertex geo a
  · have ew : w = (p.1,p.2+1) := by cases w; simp only [Prod.mk.injEq]; grind
    have ep : move p horizontal 1 = (p.1+1,p.2) := by
      simp only [move,horizontal,Prod.mk.injEq]; grind
    exact ⟨f,g,h,by rw [← ew,← ep];exact a.marked⟩
  · rcases before with z|left
    · have := tiles.tiling.fits T lt _ closed
      have := OrderedRing.zero_lt_one (R:=R)
      grind
    · exact False.elim (excludes_left tiles.pack lt (tiles.shape T lt)
        left side closed height bad)

end Seam
