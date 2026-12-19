import BlockStop
import Selection

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t : R} {i j r n s : Nat}

variable {K : R} {P Q Ht B : Nat}

/-- The chosen base side has length 16 and its opposite side to the
    initial vertex has length 4. No coordinates of the third vertex
    are supplied. -/
def AlphaStart (L : List (Tile R)) :=
  ∃ T ∈ L, ∃ w f g h, AtSide tileSize T (0,0) horizontal 1 w f g h ∧
    distance2 tileSize (move (0,0) horizontal 1) w = 16

theorem alpha_coordinates (a : AtSide tileSize T p horizontal t w f g h)
    (one : t=1) (alpha : distance2 tileSize (move p horizontal t) w = 16) :
    w = (p.1,p.2+1) := by
  let X := w.1-p.1
  let Y := w.2-p.2
  have gt := a.full.pos
  let u := distance2 tileSize p w
  let v := distance2 tileSize (move p horizontal t) w
  obtain ⟨det1,prod,sz⟩ := h_data a
  change t*Y=1 at det1
  change 256*sq t + u - v = 512*t*X+465*t*Y at prod
  unfold Pair at sz
  have e : v = 16 := alpha
  have pair : u = 225 := by
    unfold u v at *
    unfold sq at *
    grind
  have x : X = 0 := by unfold sq at prod;grind
  have y : Y = 1 := by grind
  unfold X at x
  unfold Y at y
  cases w
  simp only [Prod.mk.injEq] at *
  grind

/-- Inputs about a selected, oriented run, before growing any rows. -/
structure Selected (L : List (Tile R)) (n : Nat) (K : R) : Prop where
  start : AlphaStart L
  base : ∀ i, i < n → ∃ T ∈ L, Full T (X R i 0) horizontal 1
  stop : Stopped L n K
  side : LeftBank L n

theorem Selected.run (h : Scene L K) (sel : Selected L n K) (pos : 1 ≤ n) : Run L n := by
  refine ⟨?_,sel.base,stop_proved h pos sel.stop⟩
  obtain ⟨T,lt,w,f,g,c,a,alpha⟩ := sel.start
  have m := a.marked
  rw [alpha_coordinates a rfl alpha,
    show move ((0,0) : Point R) horizontal 1 = (0+1,0) by
      simp only [move,horizontal,Prod.mk.injEq];grind] at m
  rw [← h.norm.lower lt m]
  exact lt

/-- Section 6, after selection. No exclusion certificate is used here. -/
theorem inventory423 (h : Scene L K) (sel : Selected L n K)
    (base : Block.Base n P Q Ht B) :
    Q+B = 3 ∧ 4 ≤ n ∧ n ≤ 5 ∧ (GridH L 4 ∨ (n = 5 ∧ Trap L 5 1 0)) := by
  have steps := rules h (sel.run h base.positive) base.positive sel.side
  obtain ⟨cnt,lo,hi,alt⟩ := Block.inventory steps base
  exact ⟨cnt,lo,hi,alt.imp And.right (fun a => ⟨a.1,a.2.2⟩)⟩

/-- Only the 13 trapezoid exclusions are needed to force H(4).
    The other 21 exclusions are not needed for this implication. -/
theorem forcedH4 (h : Scene L K) (sel : Selected L n K)
    (base : Block.Base n P Q Ht B)
    (exT : 4*P+15*Q ∈ Block.trapezoids → ¬ Trap L 5 1 0) : GridH L 4 := by
  obtain ⟨cnt,lo,hi,grid | ⟨eq,tr⟩⟩ := inventory423 h sel base
  · exact grid
  obtain ⟨_,first,last,metric⟩ := base
  have h4 : 4*P+15*Q ∈ Block.starts 4 := Block.member first (by omega) (by omega) (by omega)
  have covered := List.all_eq_true.mp Block.finite_checks.2.2.1 _ h4
  exact False.elim (exT (by simpa using covered) tr)

/-- The eight origins are conditional on both families of exclusions. -/
theorem eightOrigins (h : Scene L K) (sel : Selected L n K)
    (base : Block.Base n P Q Ht B)
    (exT : 4*P+15*Q ∈ Block.trapezoids → ¬ Trap L 5 1 0)
    (exH : 4*P+15*Q ∈ Block.rejected → ¬ GridH L 4) :
    GridH L 4 ∧ 4*P+15*Q ∈ [16,31,46,61,65,69,73,77] := by
  have steps := rules h (sel.run h base.positive) base.positive sel.side
  obtain ⟨grid,member⟩ := Block.conditional_block steps base
    (fun u tr => exT u tr.2) (fun u gr => exH u gr.2)
  exact ⟨grid.2,member⟩

end Forced
