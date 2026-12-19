import BlockStep

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t : R} {i j r n s : Nat}

variable {K : R}

/-- Translate the reversed local b,c names back to the paper's names. -/
def renameEdge : Edge → Edge
  | .a => .a
  | .b => .c
  | .c => .b

theorem rename_length (e : Edge) : length fixed (renameEdge e) = length tileSize e := by
  cases e <;> rfl

theorem rename_span (w : List Edge) : span fixed (w.map renameEdge) = span tileSize w := by
  induction w with
  | nil => rfl
  | cons e t ih =>
    rw [List.map_cons]
    change length fixed (renameEdge e) + span fixed (t.map renameEdge) =
      length tileSize e + span tileSize t
    rw [rename_length,ih]

theorem rename_cross {w : List Edge} {p : Nat}
    (c : Crosses fixed (w.map renameEdge) p) : Crosses tileSize w p := by
  obtain ⟨l,e,r,eq,lo,hi⟩ := c
  have inv : ∀ s : List Edge, (s.map renameEdge).map renameEdge = s := by
    intro s
    induction s with
    | nil => rfl
    | cons x t ih => cases x <;> simp only [List.map_cons,ih] <;> rfl
  have sp (s : List Edge) : span tileSize (s.map renameEdge) = span fixed s := by
    rw [← rename_span,inv]
  refine ⟨l.map renameEdge,renameEdge e,r.map renameEdge,?_,by rw [sp];exact lo,?_⟩
  · have := congrArg (List.map renameEdge) eq
    simpa only [inv,List.map_append,List.map_cons] using this
  · have u : length tileSize (renameEdge e) = length fixed e := by cases e <;> rfl
    rw [sp,u];exact hi

theorem width_bound (h : Scene L K) (run : Run L n) (pos : 1 ≤ s) (le : s ≤ n) :
    (s:R) ≤ K := by
  obtain ⟨T,lt,a⟩ := run.base (s-1) (by omega)
  have he := (h.bounds T lt _ a.right).2
  have eq : ((s-1:Nat):R)+1 = (s:R) := by
    rw [← Semiring.natCast_succ,show s-1+1=s by omega]
  simp only [X,move,horizontal,Semiring.natCast_zero] at he
  grind

theorem first_piece (ex : Exchange L (X R i r)) :
    Piece L (level (F R) r) tileSize (i*tileSize.b) .c := by
  obtain ⟨T,lt,a,w,f,g,c,u,distA,_⟩ := ex
  have scale : 16*(F R).db = 1 := by
    have := (F R).stepB
    change ((16:Nat):R)*(F R).db = 1 at this
    grind
  have eq : dist (level (F R) r) (length tileSize .c) = a := by
    change ((15:Nat):R)*(F R).db = a
    grind
  refine ⟨T,lt,?_⟩
  rw [level_point,eq]
  exact u.full

theorem roof (h : Scene L K) (run : Run L n) (tr : Trap L s r i)
    (bound : s ≤ n) (lo : 1 ≤ r) (inside : r+i<s) :
    ∃ xs, 16*(s-r-i) ≤ span fixed (.b :: xs) ∧
      (Crosses fixed (.b :: xs) (16*(s-r-i)) → Gate L (X R (s-r) r) back) := by
  let A := level (F R) r
  have sup : Supply L A tileSize ((s-r)*tileSize.b) := by
    obtain ⟨y,ey⟩ : ∃ y : Nat, r=y+1 := ⟨r-1,by omega⟩
    unfold A
    subst r
    apply roof_supply h (level_metric h.shape (F R) (y+1))
    · rw [show y+1+(s-(y+1))=s by omega];exact width_bound h run (by omega) bound
    intro q hq;exact tr.1.2 _ _ (by omega) (by omega)
  have first := first_piece tr.2
  obtain ⟨w,walk,ge,_⟩ := reach h.pack sup _ (Piece.stop h.pack first)
  have all : Walk L A tileSize (i*tileSize.b) (.c :: w) := ⟨first,walk⟩
  have eq : (Edge.c :: w).map renameEdge = Edge.b :: w.map renameEdge := rfl
  refine ⟨w.map renameEdge,?_,?_⟩
  · rw [← eq,rename_span,span]
    change (s-r)*16 ≤ i*16+15+span tileSize w at ge
    change 16*(s-r-i) ≤ 15+span tileSize w
    omega
  · rw [← eq]
    intro cross
    have pass := all.cross (rename_cross cross)
    rw [show i*tileSize.b+16*(s-r-i)=(s-r)*tileSize.b by
      change i*16+16*(s-r-i)=(s-r)*16;omega] at pass
    unfold A at pass
    rw [level_point] at pass
    exact horizontal_pass pass

end Forced
