import FullSide
import Descent

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast

structure Track (R : Type) [Field R] [LT R] where
  origin : Point R
  dir : Point R
  unit : R
  pos : 0 < unit

variable {L : List (Tile R)} {d : Lengths} {A : Track R}

def dist (A : Track R) (n : Nat) := (n : R)*A.unit
def point (A : Track R) (i : Nat) := move A.origin A.dir (dist A i)

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem point_add (A : Track R) (i j : Nat) :
    point A (i+j) = move (point A i) A.dir (dist A j) := by
  simp only [point,move,dist,Semiring.natCast_add,Prod.mk.injEq]
  grind

theorem dist_mono (A : Track R) {i j : Nat} (h : i < j) : dist A i < dist A j := by
  apply OrderedRing.mul_lt_mul_of_pos_right _ A.pos
  obtain ⟨k,hk⟩ : ∃ k, j = i + k.succ := ⟨j-i-1, by omega⟩
  rw [hk,Semiring.natCast_add,Semiring.natCast_succ]
  have := OrderedRing.natCast_nonneg (R:=R) (a:=k)
  have := OrderedRing.zero_lt_one (R:=R)
  grind

def Piece (L : List (Tile R)) (A : Track R) (d : Lengths) (i : Nat) (e : Edge) : Prop :=
  ∃ T ∈ L, Full T (point A i) A.dir (dist A (length d e))

def Walk (L : List (Tile R)) (A : Track R) (d : Lengths) : Nat → List Edge → Prop
  | _, [] => True
  | i, e :: w => Piece L A d i e ∧ Walk L A d (i + length d e) w

def Cut (L : List (Tile R)) (A : Track R) (i : Nat) :=
  ¬ Through L (point A i) A.dir

/-- Only local coverage and the metric identification of a side
    started at a vertex. There is no prescribed word. -/
structure Supply (L : List (Tile R)) (A : Track R) (d : Lengths) (n : Nat) : Prop where
  regular : Regular L A.dir
  covers : ∀ i, i < n → Covered L (point A i) A.dir
  backs : ∀ i, i < n → Backed L (point A i) A.dir
  metric : ∀ i, i < n → ∀ T ∈ L, Start T (point A i) A.dir →
    ∃ e, Full T (point A i) A.dir (dist A (length d e))

variable {i n : Nat} {e : Edge} {w : List Edge}

theorem Piece.stop (pack : Packing L) (h : Piece L A d i e) :
    Cut L A (i + length d e) := by
  obtain ⟨_,lt,a⟩ := h
  unfold Cut
  rw [point_add]
  exact Full.terminal pack lt a

theorem Piece.positive (h : Piece L A d i e) : 0 < length d e := by
  obtain ⟨_,_,a⟩ := h
  have pos := a.pos
  by_cases z : length d e = 0
  · simp only [dist,z,Semiring.natCast_zero] at pos
    grind
  omega

theorem Piece.limit_at (h : Piece L A d i e) (ix : i ≤ n) (ne : i ≠ n)
    (cut : Cut L A n) : i + length d e ≤ n := by
  by_cases le : i + length d e ≤ n
  · exact le
  exfalso
  obtain ⟨_,lt,side⟩ := h
  have pos := dist_mono A (show 0 < n-i by omega)
  simp only [dist,Semiring.natCast_zero] at pos
  apply cut
  rw [show n = i+(n-i) by omega, point_add]
  exact Full.middle lt side (by unfold dist; grind) (dist_mono A (by omega))

theorem reach (pack : Packing L) (h : Supply L A d n) (i : Nat) (cut : Cut L A i) :
    ∃ w, Walk L A d i w ∧ n ≤ i + span d w ∧
      (Cut L A n → i ≤ n → i + span d w = n) := by
  by_cases lt : i < n
  · obtain ⟨T,ltT,s⟩ := starts pack h.regular (h.covers i lt) (h.backs i lt) cut
    obtain ⟨e,side⟩ := h.metric i lt T ltT s
    have piece : Piece L A d i e := ⟨T,ltT,side⟩
    have pos := piece.positive
    obtain ⟨w,ok,len,tight⟩ := reach pack h (i + length d e) (Piece.stop pack piece)
    refine ⟨e::w,⟨piece,ok⟩,?_,?_⟩
    · simp only [span,List.map_cons,List.sum_cons] at *; omega
    intro term _
    have eq := tight term (piece.limit_at (by omega) (by omega) term)
    simp only [span,List.map_cons,List.sum_cons] at *
    omega
  · exact ⟨[],trivial,by omega,by simp [span]; omega⟩
termination_by n-i

theorem Walk.cross (walk : Walk L A d i w) {p : Nat} (h : Crosses d w p) :
    Through L (point A (i+p)) A.dir := by
  obtain ⟨l,e,r,rfl,lo,hi⟩ := h
  induction l generalizing i p with
  | nil =>
    simp only [List.nil_append,Walk] at walk
    obtain ⟨⟨_,lt,side⟩,_⟩ := walk
    simp [span] at lo hi
    have pos := dist_mono A lo
    simp only [dist,Semiring.natCast_zero] at pos
    rw [point_add]
    exact Full.middle lt side (by unfold dist; grind) (dist_mono A hi)
  | cons first l ih =>
    simp only [List.cons_append,Walk] at walk
    simp only [span,List.map_cons,List.sum_cons] at lo hi
    rw [show i+p = (i+length d first)+(p-length d first) by omega]
    exact ih walk.2 (by unfold span; omega) (by unfold span; omega)

end Seam
