/- The finite selection argument of Section 6.1.
   A non-c edge is encoded by the endpoint carrying gamma.
   A c-edge is labelled true if its left endpoint is alpha. -/
namespace Selection

inductive Mark where
  | left | right | long (bit : Bool)
  deriving DecidableEq

open Mark

def endsG : Mark → Bool
  | right => true
  | _ => false

/-- true at the very start is a sentinel excluding gamma at the corner. -/
def Legal : Bool → List Mark → Prop
  | prev, [] => prev = false
  | prev, x::xs => (prev = true → x ≠ left) ∧ Legal (endsG x) xs

def stopped : List Mark → Prop
  | [] => True
  | x::_ => x = left

def reaches : List Mark → Prop
  | [] => True
  | left::_ => True
  | right::_ => False
  | long _::xs => reaches xs

theorem reach_spec (xs : List Mark) (r : reaches xs) :
    ∃ (bits : List Bool) (rest : List Mark), xs = bits.map long ++ rest ∧ stopped rest := by
  induction xs with
  | nil => exact ⟨[],[],rfl,True.intro⟩
  | cons x xs ih =>
    cases x with
    | left => exact ⟨[],left::xs,rfl,rfl⟩
    | right => exact False.elim r
    | long b =>
      obtain ⟨v,t,e,h⟩ := ih r
      exact ⟨b::v,t,by simp [e],h⟩

def before (prev : Bool) (pre : List Mark) : Bool :=
  List.foldl (fun _ x => endsG x) prev pre

def Found (prev : Bool) (xs : List Mark) : Prop :=
  ∃ (pre : List Mark) (b : Bool) (tail : List Bool) (post : List Mark),
    xs = pre ++ (b :: tail).map long ++ post ∧
    before prev pre = true ∧ stopped post

theorem extend {x : Mark} {xs : List Mark} {prev : Bool}
    (h : Found (endsG x) xs) : Found prev (x :: xs) := by
  obtain ⟨p,b,t,q,e,l,r⟩ := h
  exact ⟨x::p,b,t,q,by simp [e],l,r⟩

/-- Scan invariant. An unstopped left end may be discarded provided
    the current run is not stopped at the right either. -/
theorem scan (xs : List Mark) (prev : Bool) (ok : Legal prev xs)
    (inv : prev = true ∨ ¬ reaches xs) : Found prev xs := by
  induction xs generalizing prev with
  | nil => simp [Legal] at ok; simp [ok,reaches] at inv
  | cons x xs ih =>
    obtain ⟨hl,ht⟩ := (show (prev = true → x ≠ left) ∧ Legal (endsG x) xs from ok)
    cases x with
    | left =>
      have p := inv.resolve_right (fun h => h True.intro)
      exact False.elim (hl p rfl)
    | right => exact extend (ih _ ht (.inl rfl))
    | long b =>
      by_cases rs : reaches xs
      · obtain ⟨v,t,e,h⟩ := reach_spec xs rs
        have p := inv.resolve_right (fun bad => bad rs)
        exact ⟨[],b,v,t,by simp [e],p,h⟩
      · exact extend (ih _ ht (.inr rs))

theorem double_stop (xs : List Mark) (ok : Legal true xs) :
    Found true xs := scan xs true ok (.inl rfl)

/-- Either read the whole run from an alpha end, or split it at
    two facing alphas. The parts on both sides of this joint are nonempty. -/
def Choice (w : List Bool) : Prop :=
  (∃ t, w = true :: t) ∨ (∃ t, w = t ++ [false]) ∨
    ∃ l r, w = l ++ [false,true] ++ r

private theorem from_beta (w : List Bool) :
    (∃ t, false::w = t ++ [false]) ∨
    ∃ l r, false::w = l ++ [false,true] ++ r := by
  induction w with
  | nil => exact .inl ⟨[],rfl⟩
  | cons b xs ih =>
    cases b with
    | true => exact .inr ⟨[],xs,rfl⟩
    | false =>
      rcases ih with ⟨t,e⟩ | ⟨l,r,e⟩
      · exact .inl ⟨false::t,congrArg (List.cons false) e⟩
      · exact .inr ⟨false::l,r,congrArg (List.cons false) e⟩

theorem selected (xs : List Mark) (ok : Legal true xs) :
    ∃ (pre : List Mark) (bits : List Bool) (post : List Mark),
      xs = pre ++ bits.map long ++ post ∧ before true pre = true ∧
      stopped post ∧ Choice bits := by
  obtain ⟨p,b,t,q,e,l,r⟩ := double_stop xs ok
  refine ⟨p,b::t,q,e,l,r,?_⟩
  cases b with
  | true => exact .inl ⟨t,rfl⟩
  | false => exact .inr (from_beta t)

/-- Assuming the two independent angle coefficients (alpha,beta)
    the sector left by two alphas is (1,2). -/
theorem two_alphas (x y z : Nat)
    (h : x + 2*z + 2 = 3) (k : y + z = 2) :
    x = 1 ∧ y = 2 ∧ z = 0 := by omega

/-- For the three remaining rays (false=beta, true=alpha),
    at least one extreme corner must be beta. -/
theorem outside_beta (l m r : Bool)
    (one : l.toNat + m.toNat + r.toNat = 1) :
    l = false ∨ r = false := by
  revert one
  cases l <;> cases m <;> cases r <;> decide

end Selection
