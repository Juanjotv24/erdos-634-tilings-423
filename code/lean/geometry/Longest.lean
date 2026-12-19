import NormalRay

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}
variable {r n : Nat} {D : Track R}

/-- A horizontal side of length k times the longest length
    must use at least one such edge if its endpoints are acute. -/
theorem long_in_word (tiles : Dissection d L k) (F : Frame R d)
    (pa : 0 < A R d) (pc : 0 < C R d) (obt : A R d + C R d < B R d)
    (total : 0 < k*d.b) (i : Nat) (w : List Edge) (len : i+span d w = k*d.b)
    (walk : Walk L (level F 0) d i w)
    (cut : Cut L (level F 0) i)
    (prior : i = 0 ∨ ∃ U ∈ L, Enters d U (point (level F 0) i) ∧
        ∃ g ∈ U, val g (point (level F 0) i) = 0 ∧ slope g horizontal < 0) :
    Edge.b ∈ w := by
  induction w generalizing i with
  | nil =>
    simp [span] at len
    subst i
    obtain ⟨U,lu,enter,_⟩ := prior.resolve_left (by omega)
    obtain ⟨t,ht,inside⟩ := enter.sample
    have le := (tiles.inside U lu _ (fun l hl => Std.le_of_lt (inside l hl))).2.2
    rw [level_point] at le
    have := OrderedRing.mul_pos (show 0 < B R d-C R d+A R d by grind) ht
    simp only [move,normalRay,Semiring.natCast_zero] at le
    grind
  | cons e tail ih =>
    by_cases b : e = .b
    · simp [b]
    obtain ⟨part,rest⟩ := walk
    obtain ⟨T,lt,full⟩ := part
    have reg := tiles.tiling.regular (v:=horizontal) (.inl rfl)
    have start := Rim.endpoint reg lt (full_rim full) cut
    obtain ⟨s,w,f,g,h,a⟩ := at_start (tiles.shape T lt) (.inl rfl) start
    have eq := same_end a.full full
    subst s
    have short : distance2 d (point (level F 0) i)
        (move (point (level F 0) i) horizontal (dist (level F 0) (length d e))) ≠ B R d := by
      rw [(step_distance _ _ _).2]
      have id : (d.b:R)*dist (level F 0) (length d e) = (length d e:R) := by
        simp only [dist,level]
        have := congrArg (fun z => (length d e:R)*z) F.stepB
        grind
      rw [id]
      cases e with
      | a => change A R d ≠ B R d;grind
      | b => contradiction
      | c => change C R d ≠ B R d;grind
    rcases one_end (by grind) obt a short with bad|ok
    · rcases prior with init|prior
      · subst i
        obtain ⟨t,ht,inside⟩ := bad.sample
        have le := tiles.tiling.fits T lt _ (fun l hl => Std.le_of_lt (inside l hl))
        have x := origin F 0
        have := OrderedRing.mul_pos (show 0 < B R d+C R d-A R d by grind) ht
        simp only [move,normalRay,x] at le
        grind
      obtain ⟨U,lu,entered,z,lz,zero,neg⟩ := prior
      obtain ⟨_,_,u,v⟩ := (Soon.both entered bad).sample
      have same := tiles.pack U lu T lt _ u v
      subst U
      have right := a.full.right z lz
      rw [travel,zero] at right
      have := OrderedRing.mul_pos (show 0 < -slope z horizontal by grind) a.full.pos
      grind
    · apply List.mem_cons_of_mem
      refine ih (i + length d e) ?_ rest (Piece.stop tiles.pack ⟨T,lt,full⟩) ?_
      · simp only [span,List.map_cons,List.sum_cons] at *;omega
      right
      rw [point_add]
      exact ⟨T,lt,ok,h,(a.marked.faces h).mpr (by simp),a.marked.second.2.1,a.neg⟩

end Seam
