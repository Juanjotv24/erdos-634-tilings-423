/- A kernel-reduced reverse unit propagation checker. No SAT oracle. -/
namespace Trace423

abbrev Clause := List Int
abbrev Formula := List Clause
abbrev Proof := List (Clause × List Nat)

def TrueLit (v : Nat → Prop) (x : Int) : Prop :=
  if x < 0 then ¬ v x.natAbs else v x.natAbs

def Holds (v : Nat → Prop) (c : Clause) : Prop := ∃ x ∈ c, TrueLit v x
def Models (v : Nat → Prop) (db : Formula) : Prop := ∀ c ∈ db, Holds v c
def Refuted (v : Nat → Prop) (bad : Clause) : Prop := ∀ x ∈ bad, ¬ TrueLit v x
def Unsat (db : Formula) := ∀ v, ¬ Models v db

/-- The database is a stack. Hints count backwards from its newest entry. -/
def conflict (db : Formula) (bad : Clause) : List Nat → Bool
  | [] => false
  | i::is =>
    match db[i]? with
    | none => false
    | some row =>
      match row.filter (fun x => !bad.contains x) with
      | [] => is.isEmpty
      | [x] => x != 0 && conflict db ((-x)::bad) is
      | _ => false

def check (db : Formula) : Proof → Bool
  | [] => false
  | (c,h)::ps => conflict db c h &&
    (if ps.isEmpty then c.isEmpty else check (c::db) ps)

variable {v : Nat → Prop} {db : Formula} {bad : Clause} {x : Int}

theorem flip_false (ok : TrueLit v x) (nz : x ≠ 0) : ¬ TrueLit v (-x) := by
  simp only [TrueLit,Int.natAbs_neg] at *
  split <;> split at ok <;> first | contradiction | omega | exact ok | exact fun k => k ok

theorem conflict_sound (model : Models v db) (hints : List Nat)
    (uns : conflict db bad hints = true) (fail : Refuted v bad) : False := by
  induction hints generalizing bad with
  | nil => simp [conflict] at uns
  | cons i is ih =>
    rw [conflict] at uns
    cases e : db[i]? with
    | none => simp [e] at uns
    | some row =>
      obtain ⟨y,mem,ok⟩ := model row (List.mem_of_getElem? e)
      have hn : y ∉ bad := fun h => fail y h ok
      have inside : y ∈ row.filter (fun x => !bad.contains x) :=
        List.mem_filter.mpr ⟨mem,by simp [hn]⟩
      simp only [e] at uns
      generalize row.filter (fun x => !bad.contains x) = rest at inside uns
      cases rest with
      | nil => simp at inside
      | cons x xs =>
        cases xs with
        | cons => simp at uns
        | nil =>
          simp only [List.mem_singleton] at inside
          subst x
          simp at uns
          apply ih uns.2
          intro z hz
          rcases List.mem_cons.mp hz with rfl|old
          · exact flip_false ok uns.1
          exact fail z old

theorem entailed (model : Models v db) (hints : List Nat)
    (uns : conflict db bad hints = true) : Holds v bad := by
  apply Classical.byContradiction
  intro neg
  exact conflict_sound model hints uns (fun x hx ok => neg ⟨x,hx,ok⟩)

theorem sound (proof : Proof) (verified : check db proof = true) : Unsat db := by
  induction proof generalizing db with
  | nil => simp [check] at verified
  | cons step ps ih =>
    obtain ⟨c,h⟩ := step
    intro v model
    rw [check,Bool.and_eq_true] at verified
    have hc := entailed model h verified.1
    split at verified
    · have nil : c=[] := by simpa using verified.2
      simp [nil,Holds] at hc
    apply ih verified.2 v
    intro row hr
    rcases List.mem_cons.mp hr with rfl|mem
    · exact hc
    exact model row mem

theorem replay (db : Formula) (proof : Proof) (h : check db.reverse proof = true) :
    Unsat db := by
  intro v m
  exact sound proof h v (fun c hc => m c (by simpa using hc))

end Trace423
