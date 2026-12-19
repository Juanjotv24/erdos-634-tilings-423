import Separation

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
variable {v n : Point R} {A B C : Tile R}

def back (v : Point R) : Point R := (-v.1,-v.2)
def RegularPair (v n : Point R) := ∀ f : Face R, f.x ≠ 0 ∨ f.y ≠ 0 →
    slope f v = 0 → slope f n ≠ 0

def SideTest (f : Face R) (p v n : Point R) :=
  0 < val f p ∨ (val f p = 0 ∧
    (0 < slope f v ∨ (slope f v = 0 ∧ 0 < slope f n)))

def Sector (T : Tile R) (p v n : Point R) := ∀ f ∈ T, SideTest f p v n

def Tip (T : Tile R) (p v n : Point R) :=
  Sector T p v n ∧ ¬ Sector T p v (back n) ∧ ¬ Sector T p (back v) n

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem back_back (v : Point R) : back (back v)=v := by
  cases v;simp only [back,Prod.mk.injEq];grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem slope_back (f : Face R) (v : Point R) : slope f (back v) = -slope f v := by
  simp only [slope,back];grind

theorem enter_sector (a : Sector T p v n) :
    Soon fun s => Soon fun t => Inside T (move (move p v s) n t) := by
  have bulk : Soon fun s => ∀ f ∈ T, 0 < val f (move p v s) ∨
      (val f (move p v s)=0 ∧ 0 < slope f n) := by
    apply eventually_all T (fun f s => 0 < val f (move p v s) ∨
      (val f (move p v s)=0 ∧ 0 < slope f n))
    intro f lf
    simp only [travel]
    rcases a f lf with pos|⟨z,inc|⟨flat,rise⟩⟩
    · exact (affine_pos _ pos).mono fun _ yes => .inl yes
    · refine ⟨1,by grind,fun s hs _ => .inl ?_⟩
      have := OrderedRing.mul_pos inc hs;grind
    exact ⟨1,by grind,fun _ _ _ => .inr ⟨by grind,rise⟩⟩
  apply bulk.mono
  intro s h
  apply eventually_all T (fun f t => 0 < val f (move (move p v s) n t))
  intro f lf
  simp only [travel] at *
  rcases h f lf with pos|⟨z,rise⟩
  · exact affine_pos _ pos
  refine ⟨1,by grind,fun t ht _ => ?_⟩
  have := OrderedRing.mul_pos rise ht;grind

theorem limit_sector (reg : RegularPair v n)
    (normals : ∀ f ∈ T, f.x≠0 ∨ f.y≠0)
    (often : Often fun s => Often fun t => Closed T (move (move p v s) n t)) :
    Sector T p v n := by
  intro f lf
  have step : Often fun s => Often fun t =>
      0 ≤ val f p+slope f v*s+slope f n*t :=
    often.mono fun s h => h.mono fun t c => by rw [← travel,← travel];exact c f lf
  have base : Often fun s => 0 ≤ val f p+slope f v*s :=
    step.mono fun _ h => limit h
  have low := limit base
  by_cases pos : 0 < val f p
  · exact .inl pos
  obtain ⟨s,hs,_,h⟩ := step 1 (by grind)
  have := limit h
  refine .inr ⟨by grind,?_⟩
  by_cases neg : slope f v < 0
  · have := OrderedRing.mul_pos (show 0 < -(slope f v) by grind) hs;grind
  by_cases inc : 0 < slope f v
  · exact .inl inc
  have flat : slope f v=0 := by grind
  have ne := reg f (normals f lf) flat
  obtain ⟨t,ht,_,b⟩ := h 1 (by grind)
  rw [flat] at b
  by_cases bad : slope f n < 0
  · have := OrderedRing.mul_pos (show 0 < -(slope f n) by grind) ht;grind
  exact .inr ⟨flat,by grind⟩

theorem no_diagonal (a : Sector T p v n) (no : ¬ Sector T p v (back n)) :
    ¬ Sector T p (back v) (back n) := by
  intro b
  apply no
  intro f lf
  have x := a f lf
  have y := b f lf
  simp only [SideTest,slope_back] at x y ⊢
  grind

theorem single_sector (pack : Packing L) (la : A ∈ L) (lb : B ∈ L)
    (a : Sector A p v n) (b : Sector B p v n) : A=B := by
  obtain ⟨_,_,x,y⟩ := ((enter_sector a).both (enter_sector b)).sample
  obtain ⟨_,_,i,j⟩ := (x.both y).sample
  exact pack _ la _ lb _ i j

def PartitionAt (L : List (Tile R)) (V : Tile R) (p v n : Point R) :=
  Sector V p v n ↔ ∃ T ∈ L, Sector T p v n

theorem sector_partition (reg : RegularPair v n) (sh : Shaped tileSize L)
    (normals : ∀ f ∈ V, f.x≠0 ∨ f.y≠0)
    (part : ∀ q, Closed V q ↔ ∃ T ∈ L, Closed T q) : PartitionAt L V p v n := by
  constructor
  · intro sec
    have often : Often fun s => ∃ T ∈ L, Often fun t => Closed T (move (move p v s) n t) := by
      apply (enter_sector sec).often.mono
      intro s h
      apply one_recurs L (fun T t => Closed T (move (move p v s) n t))
      exact h.often.mono fun t i => (part _).mp (fun l hl => Std.le_of_lt (i l hl))
    obtain ⟨T,lt,o⟩ := one_recurs L
      (fun T s => Often fun t => Closed T (move (move p v s) n t)) often
    exact ⟨T,lt,limit_sector reg (sh T lt).normal o⟩
  rintro ⟨T,lt,sec⟩
  apply limit_sector reg normals
  exact (enter_sector sec).often.mono fun _ h => h.often.mono fun _ i =>
    (part _).mpr ⟨T,lt,fun l hl => Std.le_of_lt (i l hl)⟩

end Trace423
