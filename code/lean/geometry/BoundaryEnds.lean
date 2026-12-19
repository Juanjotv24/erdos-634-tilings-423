import Transpose

namespace Rows

theorem no_short_on_turn {d : Lengths} (sh : Short d) {k : Nat}
    (pos : 0 < k) (hk : k ≤ d.f) {w : List Edge} (len : span (Seam.turn d) w = k*d.c)
    (someB : Edge.b ∈ w) : Edge.c ∉ w := by
  rw [span_count] at len
  have hb := List.count_pos_iff.mpr someB
  have rem : total d (w.count .a) (w.count .c) (w.count .b-1) = (k-1)*d.c := by
    simp only [total,Seam.turn] at *
    rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul]
    have := Nat.mul_le_mul_right d.c hb
    simp only [Nat.one_mul] at this
    omega
  have zero := (sh.c (by omega) rem)
  intro hc
  have := List.count_pos_iff.mpr hc
  omega

end Rows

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

theorem extend_floor (tiles : Dissection d L k) (F : Frame R d)
    {e : Edge} (first : Full T (0,0) horizontal (dist (level F 0) (length d e)))
    (lt : T ∈ L) :
    ∃ tail, Walk L (level F 0) d 0 (e::tail) ∧ span d (e::tail) = k*d.b := by
  have pt : point (level F 0) 0 = (0,0) := by
    simp only [point,move,level,dist,Semiring.natCast_zero,Prod.mk.injEq];grind
  have part : Piece L (level F 0) d 0 e := ⟨T,lt,by rw [pt];exact first⟩
  have pos : 0 < k*d.b := by
    have le := (tiles.inside T lt _ first.right).2.2
    have := first.pos
    simp only [move,horizontal] at le
    have hk : 0 < k := by
      by_cases z : k=0
      · rw [z,Semiring.natCast_zero] at le;grind
      omega
    apply Nat.mul_pos hk
    by_cases z : d.b = 0
    · have step := F.stepB
      rw [z,Semiring.natCast_zero] at step
      have := OrderedRing.zero_lt_one (R:=R)
      grind
    omega
  have sum : 0+k = k := by omega
  have le := part.limit_at (Nat.zero_le _) (by omega) (right_stop tiles sum)
  obtain ⟨tail,ok,len⟩ := boundary_tail tiles sum (.inl rfl) _ le (Piece.stop tiles.pack part)
  refine ⟨tail,⟨part,ok⟩,?_⟩
  simpa only [span,List.map_cons,List.sum_cons,Nat.zero_add] using len

theorem forbid_vertical_b (sh : Short d) (geo : Geometry R d) (tiles : Dissection d L k)
    (G : Frame R (turn d)) (bound : k ≤ d.f) (lt : T ∈ L)
    (side : Full (flipTile T) (0,0) horizontal (dist (level G 0) d.b)) : False := by
  obtain ⟨tail,walk,len⟩ := extend_floor (e:=.c) tiles.transposed G side
    (List.mem_map.mpr ⟨T,lt,rfl⟩)
  have pc := (walk.1).positive
  have total : 0 < k*(turn d).b := by
    simp only [span,List.map_cons,List.sum_cons] at len
    omega
  have someB := long_in_word tiles.transposed G geo.pa geo.pb geo.obtuse total
    0 _ (by simpa using len) walk (left_stop tiles.transposed.tiling.fits rfl (origin G 0))
    (.inl rfl)
  exact no_short_on_turn sh (Nat.pos_of_mul_pos_right total) bound len someB (by simp)

theorem start_from_b (sh : Short d) (tiles : Dissection d L k)
    (bound : k ≤ d.f) (pos : 0 < k) (lt : T ∈ L)
    (side : Full T (0,0) horizontal 1) :
    ∃ w, (diagram F L k).floor 0 k w ∧ Corner d k w := by
  have base : Full T (0,0) horizontal (dist (level F 0) d.b) := by
    rw [show dist (level F 0) d.b = 1 from F.stepB];exact side
  obtain ⟨tail,walk,len⟩ := extend_floor (e:=.b) tiles F base lt
  have rest : span d tail = (k-1)*d.b := by
    simp only [span,List.map_cons,List.sum_cons,length] at *
    rw [Nat.sub_mul,Nat.one_mul];omega
  have eq : Edge.b::tail = List.replicate k Edge.b := by
    rw [pure_b sh (by omega) rest]
    cases k with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  refine ⟨_,⟨by omega,walk,len,.inl rfl⟩,?_⟩
  rw [eq]; exact corner_pure _ pos

end Seam
