import ReadSource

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

theorem respond_outer (til : Tiled L (u:R) K) (hit : touches outer c = true)
    (ok : integral c.v = true) : Answer L u c := by
  obtain ⟨_,_,_,_,_,_,m,o,x,y,z⟩ := outer_clock til
  obtain ⟨p,v,n,rp,d,un,tip,sign⟩ := read_source (cw:=true) m o x y z hit
  change ReplySign c v n at sign
  have ne : Seam.det v n ≠ 0 := by unfold ReplySign at sign;split at sign <;> grind
  obtain ⟨B,lb,b⟩ := outer_balance (shell_partition til ne) tip
  exact reply_tip til.shape lb b sign rp d un ok

theorem respond_tile (til : Tiled L (u:R) K) (lt : T ∈ L) (start : Source c u T false)
    (live : cancelled c = false) (ok : integral c.v = true) : Answer L u c := by
  obtain ⟨p,v,n,rp,d,un,tip,sign⟩ := start
  change SourceSign c v n at sign
  have ne : Seam.det v n ≠ 0 := by unfold SourceSign at sign;split at sign <;> grind
  rcases inner_balance (shell_partition til ne) til.pack lt tip with
    edge|⟨B,lb,one|two⟩
  · have := cancelled_tip (outer_clock til) edge rp d sign
    rw [live] at this;contradiction
  · refine reply_tip til.shape lb one ?_ rp d un ok
    simp only [SourceSign,Seam.det,back] at sign ⊢
    split at sign <;> grind
  refine reply_tip til.shape lb two ?_ rp (flip_along d) (flip_unit un) ok
  simp only [SourceSign,Seam.det,back] at sign ⊢
  split at sign <;> grind

/-- All active signed endpoints have a reply among the twelve candidates. -/
theorem responds (til : Tiled L (u:R) K) : Responds L u := by
  intro a c yes active'
  simp only [active,Bool.and_eq_true,Bool.not_eq_true'] at active'
  obtain ⟨⟨hit,live⟩,ok⟩ := active'
  rcases yes with rfl|⟨T,lt,_,_,_,_,_,_,m,o,x,y,z⟩
  · exact respond_outer til hit ok
  exact respond_tile til lt (read_source (cw:=false) m o x y z hit) live ok

theorem geometric_laws (til : Tiled L (u:R) K) (trap : Trap L 5 1 0) :
    LocalLaws L u K :=
  with_cuts til trap (separated til) (responds til)

theorem trapezoid_exclusion (orig : u ∈ Block.trapezoids) (til : Tiled L (u:R) K)
    (no : NoFifteen L) : ¬ Trap L 5 1 0 :=
  fun trap => no_trap orig til no (geometric_laws til trap) trap

theorem all_rejections (P : List (Tile R) → Prop) :
    Rejects P Block.trapezoids (fun M => Trap M 5 1 0) := by
  intro M J n i j l r _ til no _ _ _ orig
  exact trapezoid_exclusion orig til no

/-- The selected H(4) block in a recharted 423 dissection. -/
theorem forced_h4 (a : Dissection423 L K) :
    ∃ M, Rechart L M ∧ GridH M 4 :=
  block_from_tiling a (all_rejections _)

end Trace423
