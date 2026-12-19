import WideBank

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}

/-- The horizontal stop and the proved lift give the next row. -/
theorem next_row (sh : Short d) (geo : Geometry R d) (tiles : Dissection d L k)
    (norm : Canonical L) {r m j : Nat} (room : r+m < k) (small : m < d.f)
    (hj : 0 < j) (lt : j < m) (gaps : Gaps (diagram F L k) r m j)
    {w : List Edge} (walk : Walk L (along F r m) d 0 w)
    (crossing : Crosses d w (j*d.a)) :
    (diagram F L k).row (r+j) (m-j) := by
  have supply : Supply L (level F (r+j)) d ((m-j)*d.b) := by
    rw [show r+j = r+(j-1)+1 by omega]
    apply level_cells tiles.tiling (level_metric tiles.shape F _) (by omega)
    intro q hq
    exact gaps (q+1) (by omega) (by omega)
  obtain ⟨u,ok,len⟩ := stopped_word tiles.pack tiles.tiling.fits rfl rfl
    (origin F (r+j)) (node F r m j (by omega)) walk crossing supply
  have floor : (diagram F L k).floor (r+j) (m-j) u := by
    refine ⟨by omega,ok,len,.inr ?_⟩
    intro q hq
    rw [show r+j-1 = r+(j-1) by omega]
    exact gaps (q+1) (by omega) (by omega)
  rw [pure_b sh (by omega) len] at floor
  exact lift_proved geo tiles norm floor

/-- No angle-count or single-sector assumption. Descent applies
    to either non-a label, including an alpha-starting b-side.
    Only the gap index is bounded by f. -/
theorem short_gap (sh : Short d) (pa : 0 < d.a) (geo : Geometry R d)
    (tiles : Dissection d L k) (norm : Canonical L)
    (m : Nat) (hm : 0 < m) (small : m < d.f)
    {r n : Nat} (row : (diagram F L k).row r n) (internal : m < n) :
    (diagram F L k).ordinary r m := by
  induction m using Nat.strongRecOn generalizing r n with
  | ind m ih =>
    rcases wide_alternative geo tiles norm row hm internal with done|⟨e,ne,first⟩
    · exact done
    have room : r+m < k := by have := row.1; omega
    have chain : ∀ j, 1 ≤ j → j ≤ m → Chain (diagram F L k) r m j := by
      intro j hj bound
      induction j with
      | zero => omega
      | succ j prev =>
        by_cases z : j = 0
        · subst j
          intro t ht
          have : t = 0 := by omega
          subst t
          rw [Nat.add_zero,Nat.sub_zero]
          refine ⟨by omega,fun x lt => row.2.1 x (by omega),?_⟩
          exact row.2.2.imp_right fun below x lt => below x (by omega)
        have old := prev (by omega) (by omega)
        obtain ⟨w,walk,cross⟩ := crossing_chain sh pa tiles room
          (by omega : 0 < j) (by omega) small old ne first
        have gaps : Gaps (diagram F L k) r m j := by
          intro i hi gap
          exact ih i (by omega) hi (by omega) (old (j-1) (by omega)) gap
        intro t ht
        by_cases eq : t = j
        · subst t
          exact next_row sh geo tiles norm room small (by omega) (by omega) gaps walk cross
        exact old t (by omega)
    obtain ⟨w,walk,cross⟩ := crossing_chain sh pa tiles room hm (Nat.le_refl _)
      small (chain m hm (by omega)) ne first
    exact False.elim (Nat.not_lt_of_ge (wall tiles.tiling.fits rfl
      (last_node F r m) walk) (beyond cross))

theorem angles_proved (F : Frame R d) (sh : Short d) (pa : 0 < d.a)
    (geo : Geometry R d) (tiles : Dissection d L k) (norm : Canonical L)
    (bound : k ≤ d.f) : Angles F L k where
  gap := by
    intro r n i row pos lt
    have := row.1
    exact .inl (short_gap sh pa geo tiles norm i pos (by omega) row lt)
  lift := lift_proved geo tiles norm

theorem grid_from_caps (sh : Short d) (pa : 0 < d.a) (geo : Geometry R d)
    (tiles : Dissection d L k) (norm : Canonical L)
    (caps : Caps d (diagram F L k) k) (bound : k ≤ d.f) (T : Tile R) :
    T ∈ L ↔ Grid k T :=
  grid_without_metric sh pa tiles (angles_proved F sh pa geo tiles norm bound)
    caps bound T

end Seam
