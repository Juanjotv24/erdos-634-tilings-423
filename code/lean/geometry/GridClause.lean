import Clause423

namespace Trace423

/-- The selected four-tile base run spans 64 physical units. -/
def gridBasePoint (u x : Int) : Bool :=
  let n := x/D
  x == D*n &&
    (if n ≤ u then legal n && legal (u-n)
     else if u+64 ≤ n then legal (n-u-64) && legal (141-n)
     else (n-u)%16 == 0)

def gridAllowed (u : Nat) (p : Pt) : Bool :=
  let (x,y) := p
  let l := 180*x-48*y
  let r := 180*141*D-180*x-93*y
  decide (0 ≤ y ∧ 0 ≤ l ∧ 0 ≤ r) &&
    (y != 0 || gridBasePoint u x) &&
    ((l != 0 && r != 0) || legPoint y)

def gridFits (u : Nat) (a : Tri) : Bool := (verts a).all (gridAllowed u)


def directAt (u i j : Nat) : Tri :=
  (grid u i j,grid u (i+1) j,grid u i (j+1))

def inverseAt (u i j : Nat) : Tri :=
  (grid u (i+1) j,grid u (i+1) (j+1),grid u i (j+1))

def gridRequired (u : Nat) : List Tri :=
  outer :: (List.range 4).flatMap (fun j =>
    ((List.range (4-j)).map (fun i => directAt u i j)) ++
    ((List.range (3-j)).map (fun i => inverseAt u i j)))

structure gridModel (u : Nat) (occ : Tri → Prop) : Prop where
  rotate : ∀ a b, a ≠ outer → same a b = true → occ a → occ b
  seed : ∀ a ∈ gridRequired u, occ a
  opposite : ∃ a ∈ bank u, occ a
  boundary : ∀ a, occ a → a ≠ outer → gridFits u a = true
  pack : ∀ a b, occ a → occ b → clash a b = false
  incidence : ∀ a w, occ a → active a w = true → ∃ b ∈ replies w, b ≠ outer ∧ occ b

def gridSeedTest (u : Nat) (pos : List Tri) : Bool :=
  (gridRequired u).any (listed pos) ||
    (bank u).all (fun t => t != outer && (!gridFits u t || listed pos t))

def gridRule (u : Nat) (pos neg : List Tri) (hint : Hint) : Bool :=
  match neg, hint with
  | [], none => gridSeedTest u pos
  | [a,b], none => clash a b
  | [a], some w => active a w &&
    (replies w).all fun t => !gridFits u t || listed pos t || clash a t
  | _, _ => false

def gridJustified (u : Nat) (ts : Table) (row : Clause) (hint : Hint) : Bool :=
  gridRule u (picked ts row false) (picked ts row true) hint

def gridSweep (u : Nat) (ts : Table) : Formula → List Hint → Bool
  | [], [] => true
  | c::cs, h::hs => gridJustified u ts c h && gridSweep u ts cs hs
  | _, _ => false

variable {u : Nat} {occ : Tri → Prop} {ts : Table} {row : Clause} {pos neg : List Tri}
  {a : Tri} {hint : Hint}

theorem gridListed_sound (m : gridModel u occ) (yes : occ a) (ok : listed pos a = true) :
    ∃ b ∈ pos, occ b := by
  obtain ⟨b,hb,h⟩ := List.any_eq_true.mp ok
  simp at h
  rcases h with rfl|⟨ne,s⟩
  · exact ⟨_,hb,yes⟩
  exact ⟨_,hb,m.rotate _ _ ne s yes⟩

theorem gridRule_sound (m : gridModel u occ) (ok : gridRule u pos neg hint = true)
    (all : ∀ a ∈ neg, occ a) : ∃ t ∈ pos, occ t := by
  unfold gridRule at ok
  split at ok
  · rcases Bool.or_eq_true_iff.mp ok with forced|left
    · obtain ⟨a,ha,valid⟩ := List.any_eq_true.mp forced
      exact gridListed_sound m (m.seed a ha) valid
    obtain ⟨a,ha,yes⟩ := m.opposite
    have e := List.all_eq_true.mp left a ha
    simp at e
    exact gridListed_sound m yes (e.2.resolve_left (by rw [m.boundary a yes e.1];decide))
  · rename_i a b
    have no := m.pack a b (all _ (by simp)) (all _ (by simp))
    simp [no] at ok
  · rename_i a w
    have yes := all a (by simp)
    obtain ⟨act,cases⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨b,hb,ne,real⟩ := m.incidence _ _ yes act
    have e := List.all_eq_true.mp cases b hb
    simp [m.boundary _ real ne,m.pack _ _ yes real] at e
    exact gridListed_sound m real e
  · contradiction


theorem gridJustified_sound (m : gridModel u occ) (ok : gridJustified u ts row hint = true) :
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
  obtain ⟨t,ht,yes⟩ := gridRule_sound m ok neg
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ht
  obtain ⟨lit,sign⟩ := List.mem_filter.mp mem
  simp at sign
  exact no ⟨x,lit,by simp [TrueLit,show ¬x < 0 by omega,assignment,yes]⟩

theorem gridSweep_sound (m : gridModel u occ) (cs : Formula) (hs : List Hint)
    (ok : gridSweep u ts cs hs = true) : Models (assignment occ ts) cs := by
  induction cs generalizing hs with
  | nil => simp [Models]
  | cons c cs ih =>
    cases hs with
    | nil => contradiction
    | cons h hs =>
      rw [gridSweep,Bool.and_eq_true] at ok
      intro r hr
      rcases List.mem_cons.mp hr with rfl|mem
      · exact gridJustified_sound m ok.1
      exact ih hs ok.2 _ mem

def gridExcluded (u : Nat) : Prop := ∀ occ, ¬ gridModel u occ

theorem gridExclude (ts : Table) (cs : Formula) (hs : List Hint)
    (unsat : Unsat cs) (ok : gridSweep u ts cs hs = true) : gridExcluded u :=
  fun _ m => unsat _ (gridSweep_sound m cs hs ok)

end Trace423
