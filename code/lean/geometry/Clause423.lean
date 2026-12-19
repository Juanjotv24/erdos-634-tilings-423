import Incidence423

namespace Trace423

abbrev Table := Nat → Tri
abbrev Hint := Option Anchor

def picked (ts : Table) (row : Clause) (neg : Bool) : List Tri :=
  (row.filter (fun x => decide (x<0) == neg)).map (fun x => ts x.natAbs)

def listed (pos : List Tri) (t : Tri) : Bool :=
  pos.any fun b => t == b || (t != outer && same t b)

def seedTest (u : Nat) (pos : List Tri) : Bool :=
  (required u).any (listed pos) ||
    (bank u).all (fun t => t != outer && (!fits u t || listed pos t))

def rule (u : Nat) (pos neg : List Tri) (hint : Hint) : Bool :=
  match neg, hint with
  | [], none => seedTest u pos
  | [a,b], none => clash a b
  | [a], some w => active a w &&
    (replies w).all fun t => !fits u t || listed pos t || clash a t
  | _, _ => false

def justified (u : Nat) (ts : Table) (row : Clause) (hint : Hint) : Bool :=
  rule u (picked ts row false) (picked ts row true) hint

def sweep (u : Nat) (ts : Table) : Formula → List Hint → Bool
  | [], [] => true
  | c::cs, h::hs => justified u ts c h && sweep u ts cs hs
  | _, _ => false

variable {u : Nat} {occ : Tri → Prop} {ts : Table} {row : Clause} {pos neg : List Tri}
  {a : Tri} {hint : Hint}

theorem listed_sound (m : Model u occ) (yes : occ a) (ok : listed pos a = true) :
    ∃ b ∈ pos, occ b := by
  obtain ⟨b,hb,h⟩ := List.any_eq_true.mp ok
  simp at h
  rcases h with rfl|⟨ne,s⟩
  · exact ⟨_,hb,yes⟩
  exact ⟨_,hb,m.rotate _ _ ne s yes⟩

theorem rule_sound (m : Model u occ) (ok : rule u pos neg hint = true)
    (all : ∀ a ∈ neg, occ a) : ∃ t ∈ pos, occ t := by
  unfold rule at ok
  split at ok
  · rcases Bool.or_eq_true_iff.mp ok with forced|left
    · obtain ⟨a,ha,valid⟩ := List.any_eq_true.mp forced
      exact listed_sound m (m.seed a ha) valid
    obtain ⟨a,ha,yes⟩ := m.opposite
    have e := List.all_eq_true.mp left a ha
    simp at e
    exact listed_sound m yes (e.2.resolve_left (by rw [m.boundary a yes e.1];decide))
  · rename_i a b
    have no := m.pack a b (all _ (by simp)) (all _ (by simp))
    simp [no] at ok
  · rename_i a w
    have yes := all a (by simp)
    obtain ⟨act,cases⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨b,hb,ne,real⟩ := m.incidence _ _ yes act
    have e := List.all_eq_true.mp cases b hb
    simp [m.boundary _ real ne,m.pack _ _ yes real] at e
    exact listed_sound m real e
  · contradiction

def assignment (occ : Tri → Prop) (ts : Table) : Nat → Prop := fun i => occ (ts i)

theorem justified_sound (m : Model u occ) (ok : justified u ts row hint = true) :
    Holds (assignment occ ts) row := by
  apply Classical.byContradiction
  intro no
  have neg : ∀ a ∈ picked ts row true, occ a := by
    intro t ht
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ht
    obtain ⟨lit,sign⟩ := List.mem_filter.mp mem
    simp at sign
    apply Classical.byContradiction
    intro missing
    exact no ⟨x,lit,by simp [TrueLit,sign,assignment,missing]⟩
  obtain ⟨t,ht,yes⟩ := rule_sound m ok neg
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ht
  obtain ⟨lit,sign⟩ := List.mem_filter.mp mem
  simp at sign
  exact no ⟨x,lit,by simp [TrueLit,show ¬x < 0 by omega,assignment,yes]⟩

theorem sweep_sound (m : Model u occ) (cs : Formula) (hs : List Hint)
    (ok : sweep u ts cs hs = true) : Models (assignment occ ts) cs := by
  induction cs generalizing hs with
  | nil => simp [Models]
  | cons c cs ih =>
    cases hs with
    | nil => contradiction
    | cons h hs =>
      rw [sweep,Bool.and_eq_true] at ok
      intro r hr
      rcases List.mem_cons.mp hr with rfl|mem
      · exact justified_sound m ok.1
      exact ih hs ok.2 _ mem

def Excluded (u : Nat) : Prop := ∀ occ, ¬ Model u occ

theorem exclude (ts : Table) (cs : Formula) (hs : List Hint)
    (unsat : Unsat cs) (ok : sweep u ts cs hs = true) : Excluded u :=
  fun _ m => unsat _ (sweep_sound m cs hs ok)

end Trace423
