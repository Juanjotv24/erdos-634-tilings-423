import ReplyRead

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
variable {v n : Point R} {A B C : Tile R}
variable {d i j l : Pt} {k b₁ b₂ : Int} {r : Point R}
variable {c : Anchor}

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem swap_sizes (sz : Sizes tileSize p q w) : Sizes tileSize q p w := by
  simp only [Sizes,Pair] at *
  rw [distance_symm tileSize q p]
  grind

theorem flip_unit (un : UnitDir v) : UnitDir (back v) := by
  simp only [UnitDir,back] at *;grind

def Along (c : Anchor) (v : Point R) :=
  Reads 0 c.v v ∨ Reads 0 c.v (back v)

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] [LE R] [LT R] in
theorem flip_along (rv : Along c v) : Along c (back v) := by
  unfold Along;rw [back_back];exact Or.symm rv

def Answer (L : List (Tile R)) (u : Nat) (c : Anchor) :=
  ∃ b ∈ replies c, b ≠ outer ∧ Seen L u b

theorem via_ray (lt : T ∈ L) (m : Marked T f g h p (move p v t) w)
    (sz : Sizes tileSize p (move p v t) w) (pos : 0<t) (o : Positive p (move p v t) w)
    (rv : Along c v) (un : UnitDir v) (ok : integral c.v = true)
    (atp : Reads u c.p (if !c.last then move p v t else p)) :
    Answer L u c := by
  rcases rv with a|a
  · exact make_reply lt m sz pos o a (.inl rfl) un ok atp
  have b := read_back a
  rw [back_back] at b
  exact make_reply lt m sz pos o b (.inr rfl) un ok atp

theorem reply_tip (sh : Shaped tileSize L) (lt : T ∈ L) (tip : Tip T p v n)
    (sg : if c.last then 0 < Seam.det v n else Seam.det v n < 0)
    (rp : Reads u c.p p) (rv : Along c v) (un : UnitDir v)
    (ok : integral c.v = true) : Answer L u c := by
  obtain ⟨t,pos,w,f,g,h,m,sz,rise⟩ := tip_ray (sh T lt) tip
  have eq := ray_sign (n:=n) m pos
  have high := OrderedRing.mul_pos pos m.third.1
  split at sg
  · rename_i last
    have := OrderedRing.mul_pos sg high
    have o : 0 < orientR p (move p v t) w := positive_factor rise (by grind)
    apply via_ray lt m sz pos o rv un ok
    simpa [last]
  rename_i last
  have := OrderedRing.mul_pos (show 0 < -Seam.det v n by grind) high
  have o : 0 < -orientR p (move p v t) w := positive_factor rise (by grind)
  have rev : move (move p v t) (back v) t = p := by
    cases p;simp only [move,back,Prod.mk.injEq];grind
  have m' : Marked T g f h (move p v t) (move (move p v t) (back v) t) w := by
    rw [rev];exact m.cycle.flip
  refine via_ray lt m' ?_ pos ?_ (flip_along rv) (flip_unit un) ok ?_
  · rw [rev];exact swap_sizes sz
  · rw [rev];unfold orientR at o;unfold Positive;grind
  rw [rev];simpa [last]

end Trace423
