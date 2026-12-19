import BlockScene

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t : R} {i j r n s : Nat}

variable {K : R} {d : Lengths}
theorem short_segment {D : Track R} {n i : Nat} (pack : Packing L)
    (walk : Walk L D d i (List.replicate n Edge.a)) (first : Cut L D i)
    (x : Nat) (lt : x < n) :
    Cut L D (i+x*d.a) ∧ Piece L D d (i+x*d.a) .a := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ,Walk] at walk
    cases x with
    | zero => simpa only [Nat.zero_mul,Nat.add_zero] using And.intro first walk.1
    | succ x =>
      have next := ih walk.2 (Piece.stop pack walk.1) x (by omega)
      rw [Nat.succ_mul,show i+(x*d.a+d.a) = i+length d .a+x*d.a by simp only [length];omega]
      exact next


theorem short_word (hi : r ≤ 3) {w : List Edge} (eq : span tileSize w = r*tileSize.a) :
    w = List.replicate r Edge.a := by
  rw [span_count] at eq
  change w.count .a * 4 + w.count .b * 16 + w.count .c * 15 = r*4 at eq
  have hb : w.count .b = 0 := by omega
  have hc : w.count .c = 0 := by omega
  have ha : w.count .a = r := by omega
  clear eq hi
  induction w generalizing r with
  | nil => simp at ha; simp [← ha]
  | cons e t ih =>
    cases e <;> simp at ha hb hc
    subst r
    rw [List.replicate_succ]
    exact congrArg (List.cons Edge.a) (ih hb hc rfl)

theorem at_node (le : j ≤ s) :
    point (along (F R) 0 s) (j*tileSize.a) = X R (s-j) j := by
  rw [node _ _ _ _ le,level_point,Nat.zero_add];rfl

theorem floor_cut (h : Scene L K) (s : Nat) :
    Cut L (along (F R) 0 s) 0 := by
  rintro ⟨T,lt,⟨a,_,_,_,neg,_,_,left,_⟩,_⟩
  have low := (h.bounds _ lt _ left).1
  simp only [point,move,along,diagonal,dist,Semiring.natCast_zero] at low
  grind

theorem Gate.room (g : Gate L (X R (s-r) r) v) (h : Scene L K) (le : r ≤ s) :
    (s:R) < K := by
  obtain ⟨U,lu,vert,_⟩ := g
  obtain ⟨t,pos,cl⟩ := vert.sample
  have upb := (h.bounds _ lu _ cl).2
  have eq : (s:R) = ((s-r:Nat):R) + (r:R) := by
    rw [← Semiring.natCast_add,Nat.sub_add_cancel le]
  simp only [move,X,up] at upb
  grind

def Band (L : List (Tile R)) (s r : Nat) :=
  ∀ j : Nat, j < r → inverse ((s-j-1:Nat):R) (j:R) ∈ L

/-- A crossing above the right endpoint forces every tile of the
    outer diagonal, in descending order. -/
theorem fill_band (h : Scene L K) (patch : Patch L s r) (le : r ≤ s)
    (hi : r ≤ 3) (g : Gate L (X R (s-r) r) back) (j : Nat) (hj : j < r) :
    inverse ((s-j-1:Nat):R) (j:R) ∈ L := by
  let A := along (F R) 0 s
  have cover : Supply L A tileSize (r*tileSize.a) := by
    apply slope_supply h (along_metric h.shape (F R) 0 s) _ le
    · intro q hq;rw [Nat.zero_add];exact patch.1 _ _ hq (by omega)
    rw [Nat.zero_add];exact g.room h le
  have first := floor_cut h s
  have last : Cut L A (r*tileSize.a) := by
    unfold Cut A;rw [at_node le];exact g.dcut h.pack h.shape
  obtain ⟨w,walk,_,stop⟩ := reach h.pack cover 0 first
  rw [short_word (w:=w) hi (by simpa using stop last (Nat.zero_le _))] at walk
  have step : ((s-j:Nat):R) = ((s-j-1:Nat):R)+1 := by
    rw [← Semiring.natCast_succ,show (s-j-1)+1 = s-j by omega]
  have next : Gate L (X R (s-(j+1)) (j+1)) back := by
    by_cases eq : j+1 = r
    · rw [eq];exact g
    apply inverse_gate _ rfl
    simp only [X]
    rw [show ((s-(j+1):Nat):R)-1 = ((s-(j+1)-1:Nat):R) by
      have u : ((s-(j+1):Nat):R) = ((s-(j+1)-1:Nat):R)+1 := by
        rw [← Semiring.natCast_succ,show (s-(j+1)-1)+1 = s-(j+1) by omega]
      grind]
    exact fill_band h patch le hi g (j+1) (by omega)
  obtain ⟨cut,T,lt,full⟩ := short_segment h.pack walk first j hj
  simp only [Nat.zero_add,A,Cut,at_node (show j ≤ s by omega)] at full cut
  have unit : dist (along (F R) 0 s) (length tileSize .a) = 1 := (F R).stepA
  rw [unit] at full
  obtain ⟨w,f,b,c,a⟩ := cut_side (.inr rfl) h.shape lt full cut
  have eq : move (X R (s-j) j) diagonal 1 = X R (s-(j+1)) (j+1) := by
    rw [show s-(j+1) = s-j-1 by omega]
    simp only [X,move,diagonal,Semiring.natCast_succ,Prod.mk.injEq];grind
  rw [← eq] at next
  have tile := lower_choice h.pack h.shape h.norm next lt a
  simp only [X,step,show ((s-j-1:Nat):R)+1-1 = ((s-j-1:Nat):R) by grind] at tile
  exact tile
termination_by r-j

end Forced
