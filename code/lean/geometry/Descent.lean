import Banks

namespace Rows

/-- A side is a word of edges. For a,b the Boolean is true if
    gamma is on the right. Edges c have no obtuse end. An initial
    true sentinel forbids gamma at the first corner. -/
abbrev Side := List (Edge × Bool)

def Admissible : Bool → Side → Prop
  | g, [] => g = false
  | _, (.c, _) :: xs => Admissible false xs
  | g, (_, right) :: xs => (g = false ∨ right = true) ∧ Admissible right xs

theorem must_have_c (s : Side) (h : Admissible true s) :
    Edge.c ∈ s.map Prod.fst := by
  induction s with
  | nil => simp [Admissible] at h
  | cons x xs ih =>
    obtain ⟨e,bit⟩ := x
    cases e <;> cases bit <;> simp [Admissible] at h ⊢ <;> simpa using ih h

/-- Each complete b-edge of a row that starts with alpha ends with
    gamma, forcing its successor to start with alpha as well. -/
theorem oriented (s : Side) (start : Bool)
    (ok : Admissible start (s ++ [(.c,false)]))
    (initial : start = true)
    (pure : ∀ t ∈ s, t.1 = Edge.b) :
    ∀ t ∈ s, t.2 = true := by
  subst start
  induction s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨e,bit⟩ := x
    have head : e = Edge.b := pure (e,bit) (by simp)
    subst e
    cases bit with
    | false => simp [Admissible] at ok
    | true =>
      simp only [List.cons_append, Admissible] at ok
      have tail := ih (fun t ht => pure t (by simp [ht])) ok.2
      simpa using tail

/-- Two boundary words starting at a single alpha tile. -/
structure Corner (d : Lengths) (k : Nat) (bottom : List Edge) : Prop where
  data : ∃ labels : Side, let side := labels.map Prod.fst
    span d side = k*d.c ∧ Admissible true labels ∧
    span d bottom = k*d.b ∧
    ((∃ l r, bottom = Edge.b :: l ∧ side = Edge.c :: r) ∨
     (∃ l r, bottom = Edge.c :: l ∧ side = Edge.b :: r))

theorem first_row {d : Lengths} (sh : Short d) {k : Nat} (pos : 0 < k)
    (bound : k ≤ d.f) {w : List Edge} (corner : Corner d k w) :
    w = List.replicate k Edge.b := by
  obtain ⟨labels,hs,hg,hw,ends⟩ := corner.data
  have noB := no_b_on_c sh bound hs (must_have_c labels hg) pos
  rcases ends with ⟨l,r,hl,_⟩ | ⟨l,r,_,hr⟩
  · subst w
    cases k with
    | zero => omega
    | succ k =>
      have tail : span d l = k*d.b := by
        simp only [span, List.map_cons, List.sum_cons, length, Nat.succ_mul] at *
        omega
      exact congrArg (List.cons Edge.b) (pure_b sh (by omega) tail)
  · simp [hr] at noB

/-- The state predicates are deliberately uninterpreted. Rows and gaps
   are indexed from the actual left boundary, with height first.
   floor r n w records a stopped interval above a supported floor,
   of width n in b-units, with complete upper edges w. -/
structure Diagram where
  row : Nat → Nat → Prop
  ordinary : Nat → Nat → Prop
  reversed : Nat → Nat → Prop
  floor : Nat → Nat → List Edge → Prop
  far : Nat → Nat → Nat → List Edge → Prop

def Chain (D : Diagram) (r m j : Nat) : Prop :=
  ∀ t, t < j → D.row (r+t) (m-t)

/-- Local geometric inputs still to be derived from a Euclidean tiling.
The last two rules concern one exposed diagonal level at a time. -/
structure Local (d : Lengths) (D : Diagram) : Prop where
  truncateRow : ∀ {r n i}, D.row r n → i ≤ n → D.row r i
  gap : ∀ {r n i}, D.row r n → 0 < i → i < n →
    D.ordinary r i ∨ D.reversed r i
  lift : ∀ {r n}, D.floor r n (List.replicate n Edge.b) → D.row r n
  bank : ∀ {r m j}, D.reversed r m → 0 < j → j ≤ m → Chain D r m j →
    ∃ t, D.far r m j (.c :: t) ∧ j*d.a ≤ span d (.c :: t)
  wall : ∀ {r m j w}, D.far r m j w → span d w ≤ m*d.a
  stop : ∀ {r m j w}, D.far r m j w → j < m → Crosses d w (j*d.a) →
    (∀ i, 0 < i → i < m-(j-1) → D.ordinary (r+(j-1)) i) →
    ∃ u, D.floor (r+j) (m-j) u ∧ span d u = (m-j)*d.b

theorem beyond {d : Lengths} {w : List Edge} {p : Nat}
    (c : Crosses d w p) : p < span d w := by
  obtain ⟨l,x,r,rfl,_,h⟩ := c
  simp only [span,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at *
  omega

/-- Descent is global in height. No upper bound on k occurs here. -/
theorem descent {d : Lengths} (sh : Short d) (pa : 0 < d.a)
    {D : Diagram} (g : Local d D) (m : Nat) (hm : 0 < m) (small : m < d.f)
    {r n : Nat} (row : D.row r n) (internal : m < n) :
    ¬ D.reversed r m := by
  induction m using Nat.strongRecOn generalizing r n with
  | ind m ih =>
    intro rev
    have chain : ∀ j, 1 ≤ j → j ≤ m → Chain D r m j := by
      intro j hj bound
      induction j with
      | zero => omega
      | succ j prev =>
        by_cases z : j = 0
        · subst j
          intro t ht
          have : t = 0 := by omega
          simpa [this] using g.truncateRow row (Nat.le_of_lt internal)
        have old := prev (by omega) (by omega)
        obtain ⟨tail,far,reaches⟩ := g.bank rev (by omega : 0 < j) (by omega) old
        have cross := forced_crossing sh (by omega : j < d.f)
          (Nat.mul_pos (by omega) pa) reaches
        have ordinary : ∀ i, 0 < i → i < m-(j-1) → D.ordinary (r+(j-1)) i := by
          intro i hi gap
          have prior := old (j-1) (by omega)
          exact (g.gap prior hi gap).resolve_right
            (ih i (by omega) hi (by omega) prior gap)
        obtain ⟨w,fl,len⟩ := g.stop far (by omega) cross ordinary
        rw [pure_b sh (by omega) len] at fl
        intro t ht
        by_cases eq : t = j
        · subst t; exact g.lift fl
        exact old t (by omega)
    obtain ⟨tail,far,reaches⟩ := g.bank rev hm (Nat.le_refl _) (chain m hm (by omega))
    exact Nat.not_lt_of_ge (g.wall far)
      (beyond (forced_crossing sh small (Nat.mul_pos hm pa) reaches))

/-- Geometry needed to start and restart the argument. A cut at a full
    strip must expose the two sides of the smaller translated target. -/
structure Caps (d : Lengths) (D : Diagram) (k : Nat) : Prop where
  start : ∃ w, D.floor 0 k w ∧ Corner d k w
  peel : ∀ {r n}, r + n = k → 1 < n → D.row r n →
    (∀ i, 0 < i → i < n → D.ordinary r i) →
    ∃ w, D.floor (r+1) (n-1) w ∧ Corner d (n-1) w

/-- All direct rows and all inverse gap placements of the grid.
    This is a result about diagrams satisfying the explicit interfaces,
    not yet a theorem quantifying over Euclidean tilings. -/
theorem grid_rows {d : Lengths} (sh : Short d) (pa : 0 < d.a)
    {D : Diagram} (g : Local d D) {k : Nat} (cap : Caps d D k)
    (bound : k ≤ d.f) (r : Nat) (hr : r < k) :
    D.row r (k-r) ∧ ∀ i, 0 < i → i < k-r → D.ordinary r i := by
  induction r with
  | zero =>
    obtain ⟨w,fl,cs⟩ := cap.start
    rw [first_row sh hr bound cs] at fl
    have row := g.lift fl
    refine ⟨row, ?_⟩
    intro i hi gap
    exact (g.gap row hi gap).resolve_right (descent sh pa g i hi (by omega) row gap)
  | succ r ih =>
    obtain ⟨prev,gaps⟩ := ih (by omega)
    obtain ⟨w,fl,cs⟩ := cap.peel (by omega) (by omega) prev gaps
    rw [first_row sh (by omega) (by omega) cs] at fl
    have row : D.row (r+1) (k-(r+1)) := g.lift fl
    refine ⟨row, ?_⟩
    intro i hi gap
    exact (g.gap row hi gap).resolve_right (descent sh pa g i hi (by omega) row gap)

end Rows
