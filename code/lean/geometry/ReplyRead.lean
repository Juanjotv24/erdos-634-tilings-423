import UnitRead

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
variable {v n : Point R} {A B C : Tile R}
variable {d i j l : Pt} {k b₁ b₂ : Int} {r : Point R}
variable {a₀ : Anchor}

theorem negative_integral (ok : integral d = true) : integral (mul (-1) d) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨k,i,j⟩ mem
  have pos : 0<k := by simp [layouts] at mem;grind
  have h := List.all_eq_true.mp ok (k,i,j) mem
  let r := divide (thirdNumer k i j d) (2*k)
  have old : mul (2*k) r=thirdNumer k i j d := of_decide_eq_true (by
    exact decide_eq_true (eq_of_beq h))
  have eq : thirdNumer k i j (mul (-1) d)=mul (2*k) (mul (-1) r) := by
    simp only [thirdNumer,mul,plus,Prod.mk.injEq] at old ⊢;grind
  change (mul (2*k) (divide (thirdNumer k i j (mul (-1) d)) (2*k)) ==
    thirdNumer k i j (mul (-1) d)) = true
  rw [eq]
  have div (p : Pt) : divide (mul (2*k) p) (2*k) = p := by
    simp only [divide,mul,Int.mul_ediv_cancel_left _ (show 2*k ≠ 0 by omega)]
  rw [div];simp

theorem not_outer (o : Positive p q w) (i : Reads u a.1 p) (j : Reads u a.2.1 q)
    (l : Reads u a.2.2 w) : a ≠ outer := by
  intro eq;subst a
  simp only [Reads,outer,D,Ring.intCast_mul] at i j l
  have x : 16*(q.1-p.1)= -627 := by grind
  have y : q.2-p.2=48 := by grind
  have z : w.2-p.2=0 := by grind
  have high : 0<w.1-p.1 := by grind
  unfold Positive at o
  rw [z,y] at o;grind

theorem make_reply (lt : T ∈ L) (m : Marked T f g h p (move p v t) w)
    (sz : Sizes tileSize p (move p v t) w) (pos : 0<t) (o : Positive p (move p v t) w)
    (rv : Reads 0 d v) (dir : d=a₀.v ∨ d=mul (-1) a₀.v)
    (un : UnitDir v) (ok : integral a₀.v = true)
    (atp : Reads u a₀.p (if !a₀.last then move p v t else p)) :
    ∃ b ∈ replies a₀, b ≠ outer ∧ Seen L u b := by
  obtain ⟨k,i,j,mem,kp,len⟩ := lengths_layout sz
  obtain ⟨eq,x,y⟩ := projection un pos sz o len kp
  subst t
  have intd : integral d = true := by
    rcases dir with e|e
    · rw [e];exact ok
    rw [e];exact negative_integral ok
  have exact' : mul (2*k) (divide (thirdNumer k i j d) (2*k)) = thirdNumer k i j d :=
    eq_of_beq (List.all_eq_true.mp intd (k,i,j) mem)
  let r := if !a₀.last then minus a₀.p (mul k d) else a₀.p
  have rp : Reads u r p := by
    unfold r
    split
    · rename_i yes
      rw [ite_eq_left yes] at atp
      have s := read_move atp (read_back rv) k
      rw [show move (move p v (k:R)) (back v) (k:R) = p by
        cases p;simp only [move,back,Prod.mk.injEq];grind] at s
      rw [show minus a₀.p (mul k d) = plus a₀.p (mul k (mul (-1) d)) by
        simp only [minus,mul,plus,Prod.mk.injEq];grind]
      exact s
    · rename_i no
      rwa [ite_eq_right no] at atp
  have rq := read_move rp rv k
  have rw' := read_third rp rv kp exact' x y
  refine ⟨candidate a₀.p d (!a₀.last) k i j,List.mem_flatMap.mpr ⟨(k,i,j),mem,?_⟩,
    not_outer o rp rq rw',Or.inr ⟨T,lt,f,g,h,_,_,_,m,o,rp,rq,rw'⟩⟩
  rcases dir with rfl|rfl <;> simp

end Trace423
