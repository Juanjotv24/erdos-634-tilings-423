import FromTiling
import Incidence423

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

/-- Change of basis, with denominators cleared. -/
def Reads (u : Nat) (a : Pt) (p : Point R) : Prop :=
  16*(a.1 : R) = (D:R)*(16*(u:R)+256*p.1+225*p.2) ∧
  4*(a.2 : R) = (D:R)*15*p.2

def Positive (p q w : Point R) : Prop :=
  0 < (q.1-p.1)*(w.2-p.2)-(w.1-p.1)*(q.2-p.2)

def Seen (L : List (Tile R)) (u : Nat) (a : Tri) : Prop :=
  a = outer ∨ ∃ T ∈ L, ∃ f g h p q w, Marked T f g h p q w ∧ Positive p q w ∧
    Reads u a.1 p ∧ Reads u a.2.1 q ∧ Reads u a.2.2 w

theorem turn (yes : Seen L u a) (ne : a ≠ outer) : Seen L u (cycle a) := by
  rcases yes with h|⟨T,lt,f,g,h,p,q,w,m,o,x,y,z⟩
  · contradiction
  exact Or.inr ⟨T,lt,g,h,f,q,w,p,m.cycle,by unfold Positive at *; grind,y,z,x⟩

theorem orient (ne : a ≠ outer) (eq : same a b = true) (yes : Seen L u a) :
    Seen L u b := by
  simp [same] at eq
  rcases eq with (rfl|rfl)|rfl
  · exact yes
  · rcases yes with h|⟨T,lt,f,g,h,p,q,w,m,o,x,y,z⟩
    · contradiction
    exact Or.inr ⟨T,lt,h,f,g,w,p,q,m.cycle.cycle,by unfold Positive at *; grind,z,x,y⟩
  exact turn yes ne

theorem direct_marks (x y : R) :
    Marked (direct x y) ⟨-1,-1,x+y+1⟩ ⟨1,0,-x⟩ ⟨0,1,-y⟩
      (x,y) (x+1,y) (x,y+1) := by
  constructor
  · simp [direct]; grind
  all_goals simp only [val]; grind

theorem inverse_marks (x y : R) :
    Marked (inverse x y) ⟨0,-1,y+1⟩ ⟨1,1,-(x+y+1)⟩ ⟨-1,0,x+1⟩
      (x+1,y) (x+1,y+1) (x,y+1) := by
  constructor
  · simp [inverse]; grind
  all_goals simp only [val]; grind

theorem first_row (patch : Patch L 5 1) (u i : Nat) (hi : i < 5) :
    Seen L u (grid u i 0,grid u (i+1) 0,grid u i 1) := by
  refine Or.inr ⟨_,patch.1 i 0 (by decide) hi,_,_,_,_,_,_,direct_marks _ _,?_,?_,?_,?_⟩
  · unfold Positive; grind
  all_goals
    simp only [Reads,grid,D,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast]
    grind

theorem second_row (patch : Patch L 5 1) (u i : Nat) (hi : i < 4) :
    Seen L u (grid u (i+1) 0,grid u (i+1) 1,grid u i 1) := by
  refine Or.inr ⟨_,patch.2 i 0 (by decide) (by omega),_,_,_,_,_,_,inverse_marks _ _,?_,?_,?_,?_⟩
  · unfold Positive; grind
  all_goals
    simp only [Reads,grid,D,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast]
    grind

theorem swap_read (exchange : Exchange L (X R 0 1)) (u : Nat) :
    Seen L u (swapped u) := by
  obtain ⟨T,lt,t,w,f,g,h,m,len,x,y⟩ := exchange
  refine Or.inr ⟨T,lt,_,_,_,_,_,_,m.marked.flip.cycle,?_,?_,?_,?_⟩
  all_goals
    simp only [Positive,Reads,swapped,plus,grid,D,X,move,horizontal,
      Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast] at *
    try grind
  have e : (16*t)*(15*(w.2-1))=15*16 := by grind
  have one : t*(w.2-1)=1 := by grind
  grind

theorem seeds (trap : Trap L 5 1 0) (u : Nat) : ∀ a ∈ required u, Seen L u a := by
  intro a ha
  simp only [required,List.mem_append,List.mem_singleton] at ha
  rcases ha with (rfl|strip')|more
  · exact Or.inl rfl
  · simp only [strip,List.mem_append,List.mem_map] at strip'
    rcases strip' with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · simp at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · exact first_row trap.1 u 0 (by decide)
      · exact first_row trap.1 u 1 (by decide)
      · exact first_row trap.1 u 2 (by decide)
      · exact first_row trap.1 u 3 (by decide)
      · exact first_row trap.1 u 4 (by decide)
    · simp at hi
      rcases hi with rfl|rfl|rfl|rfl
      · exact second_row trap.1 u 0 (by decide)
      · exact second_row trap.1 u 1 (by decide)
      · exact second_row trap.1 u 2 (by decide)
      · exact second_row trap.1 u 3 (by decide)
  split at more
  · rw [List.mem_singleton.mp more]
    exact swap_read trap.2 u
  contradiction

end Trace423
