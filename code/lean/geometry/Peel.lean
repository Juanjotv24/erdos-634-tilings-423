import BoundaryWalk

namespace Seam
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

open Rows
attribute [local instance] Semiring.natCast
variable {d : Lengths} {L : List (Tile R)} {T : Tile R}
  {p q u v : Point R} {f g h : Face R}
variable {w : Point R} {F : Frame R d} {k : Nat}
variable {r n : Nat} {D : Track R}

/-- Corner stores numerical data only. Once the actual floor has
    been shown pure, a word of c labels witnesses its arithmetic
    side condition. No assertion about a physical vertical side
    is made by this auxiliary witness. -/
theorem corner_pure (d : Lengths) (hn : 0 < n) :
    Corner d n (List.replicate n Edge.b) := by
  have length_c : span d ((List.replicate n (Edge.c,false)).map Prod.fst) = n*d.c := by
    simp [span,length]
  have ok : ∀ m : Nat, Admissible false (List.replicate m (Edge.c,false)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ];exact ih
  refine ⟨List.replicate n (.c,false),length_c,?_,by simp [span,length],?_⟩
  · cases n with
    | zero => omega
    | succ m => rw [List.replicate_succ]; exact ok m
  · cases n with
    | zero => omega
    | succ m =>
      exact .inl ⟨List.replicate m .b,List.replicate m .c,
        List.replicate_succ,by simp [List.replicate_succ]⟩

theorem pure_floor (sh : Short d) (tiles : Dissection d L k) (sum : r+n = k)
    (support : supported L r n) (small : n < d.f) :
    (diagram F L k).floor r n (List.replicate n Edge.b) := by
  obtain ⟨w,ok,len⟩ := boundary_word F tiles sum support
  rw [pure_b sh small len] at ok len
  exact ⟨by omega,ok,len,support⟩

theorem peel_proved (sh : Short d) (tiles : Dissection d L k) (bound : k ≤ d.f)
    (sum : r+n = k) (gt : 1 < n)
    (gaps : ∀ i, 0 < i → i < n → (diagram F L k).ordinary r i) :
    ∃ w, (diagram F L k).floor (r+1) (n-1) w ∧ Corner d (n-1) w := by
  have support : supported L (r+1) (n-1) := by
    right
    intro x lt
    exact gaps (x+1) (by omega) (by omega)
  exact ⟨_,pure_floor sh tiles (by omega) support (by omega),corner_pure d (by omega)⟩

theorem caps_below (F : Frame R d) (sh : Short d) (tiles : Dissection d L k)
    (pos : 0 < k) (small : k < d.f) : Caps d (diagram F L k) k where
  start := ⟨_,pure_floor sh tiles (by omega) (.inl rfl) small,corner_pure d pos⟩
  peel := fun sum gt _ gaps => peel_proved sh tiles (by omega) sum gt gaps

theorem below_grid (F : Frame R d) (sh : Short d) (pa : 0 < d.a)
    (geo : Geometry R d) (tiles : Dissection d L k) (pos : 0 < k)
    (small : k < d.f) : GeometricGrid L k :=
  geometric_grid sh pa geo tiles (by omega)
    (caps_below F sh (normalized_dissection tiles) pos small)

end Seam
