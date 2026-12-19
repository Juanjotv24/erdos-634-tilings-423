import Transpose
import Origins

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t : R} {i j r n s : Nat}

/-- In the local E,F chart the horizontal edge has length 16
    and the vertical edge length 15. -/
abbrev tileSize := turn fixed

def back : Point R := (1,-1)

/-- A tile covers a short upward segment but excludes every
    positive point on the specified ray. Its vertical ray need not
    be in the strict interior. -/
def Gate (L : List (Tile R)) (p v : Point R) :=
  ∃ U ∈ L, (Soon fun t => Closed U (move p up t)) ∧
    ∀ t : R, 0 < t → ¬ Closed U (move p v t)

theorem Gate.blocks (gate : Gate L p v) (pack : Packing L) (sh : Shaped tileSize L)
    (lt : T ∈ L) (pos : 0 < t) (ray : Closed T (move p v t)) :
    ¬ Soon (fun a => Inside T (move p up a)) := by
  rintro inward
  obtain ⟨U,lu,vertical,free⟩ := gate
  obtain ⟨_,_,a,b⟩ := (vertical.both inward).sample
  have eq := touch pack lu lt (sh U lu) a b
  subst U
  exact free t pos ray

theorem Gate.hcut (gate : Gate L p horizontal) (pack : Packing L)
    (sh : Shaped tileSize L) : ¬ Through L p horizontal := by
  rintro ⟨T,lt,a,_⟩
  have e := a.enters
  obtain ⟨_,_,_,_,_,pos,_,_,right,_⟩ := a
  exact gate.blocks pack sh lt pos right e

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem back_step (p : Point R) (s : R) :
    move p diagonal s = move p back (-s) := by
  simp only [move,diagonal,back,Prod.mk.injEq];grind

theorem Gate.dcut (gate : Gate L p back) (pack : Packing L)
    (sh : Shaped tileSize L) : ¬ Through L p diagonal := by
  rintro ⟨T,lt,a,_⟩
  have e := a.enters
  obtain ⟨s,_,_,_,neg,_,_,left,_,_⟩ := a
  rw [back_step] at left
  exact gate.blocks pack sh lt (show 0 < -s by grind) left e

theorem inverse_gate (tile : inverse (p.1-1) p.2 ∈ L) (dir : v.1 = 1) :
    Gate L p v := by
  refine ⟨_,tile,⟨1,OrderedRing.zero_lt_one,?_⟩,?_⟩
  · intro s hs hi
    simp only [Closed,inverse,List.forall_mem_cons,val,move,up]
    grind
  · intro s hs closed
    simp only [Closed,inverse,List.forall_mem_cons,val,move,dir] at closed
    grind

theorem horizontal_pass (pass : Through L p horizontal) : Gate L p back := by
  obtain ⟨T,lt,a,f,lf,z⟩ := pass
  refine ⟨T,lt,a.enters.mono (fun _ inside l hl => Std.le_of_lt (inside l hl)),?_⟩
  intro s hs closed
  rcases a.face f lf with pos|⟨_,flat,rise⟩
  · grind
  have le := closed f lf
  rw [travel,z] at le
  have := OrderedRing.mul_pos rise hs
  simp only [slope,horizontal,up,back] at flat this le
  have fx : f.x = 0 := by grind
  rw [fx] at le
  grind

/-- Abstract only the half-plane property at a left-bank crossing. -/
def LeftPass (L : List (Tile R)) (p : Point R) :=
  ∃ U ∈ L, (Soon fun s => Closed U (move p up s)) ∧ ∀ q, Closed U q → q.1 ≤ p.1

theorem LeftPass.gate (a : LeftPass L p) (dir : v.1 = 1) : Gate L p v := by
  obtain ⟨U,lu,cover,left⟩ := a
  refine ⟨U,lu,cover,fun s hs closed => ?_⟩
  have := left _ closed
  simp only [move,dir] at this
  grind

end Forced
