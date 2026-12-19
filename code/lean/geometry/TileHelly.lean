import PlaneHelly

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
def Enters (T V : Tile R) := ∀ f ∈ T, ∃ p, 0 < val f p ∧ Closed V p

theorem strict_entry (a : Enters T V) (solid : ∃ q, Inside V q)
    (lf : f ∈ T) : ∃ p, 0 < val f p ∧ Inside V p := by
  obtain ⟨p,hp,c⟩ := a f lf
  obtain ⟨q,i⟩ := solid
  have sm : Soon fun t : R => t < 1 := ⟨1,by grind,fun _ _ h => h⟩
  obtain ⟨t,ht,small,pos⟩ := (sm.both (affine_pos (val f q-val f p) hp)).sample
  refine ⟨blend p q t,?_,?_⟩
  · rw [blend_val];grind
  intro l hl
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (c l hl)
  have := OrderedRing.mul_pos ht (i l hl)
  rw [blend_val];grind

theorem two_way (a : Enters T V) (b : Enters V T)
    (s : ∃ q, Inside T q) (t : ∃ q, Inside V q) : ∃ p, Inside T p ∧ Inside V p := by
  suffices ∃ p, Inside (T++V) p by
    obtain ⟨p,ip⟩ := this
    exact ⟨p,fun l hl => ip l (by simp [hl]),fun l hl => ip l (by simp [hl])⟩
  apply plane_helly
  intro f lf g lg h lh
  simp only [List.mem_append] at lf lg lh
  rcases lf with lf|lf <;> rcases lg with lg|lg <;> rcases lh with lh|lh
  · obtain ⟨p,i⟩ := s;exact ⟨p,i f lf,i g lg,i h lh⟩
  · obtain ⟨p,l,i⟩ := strict_entry b s lh;exact ⟨p,i f lf,i g lg,l⟩
  · obtain ⟨p,l,i⟩ := strict_entry b s lg;exact ⟨p,i f lf,l,i h lh⟩
  · obtain ⟨p,l,i⟩ := strict_entry a t lf;exact ⟨p,l,i g lg,i h lh⟩
  · obtain ⟨p,l,i⟩ := strict_entry b s lf;exact ⟨p,l,i g lg,i h lh⟩
  · obtain ⟨p,l,i⟩ := strict_entry a t lg;exact ⟨p,i f lf,l,i h lh⟩
  · obtain ⟨p,l,i⟩ := strict_entry a t lh;exact ⟨p,i f lf,i g lg,l⟩
  obtain ⟨p,i⟩ := t;exact ⟨p,i f lf,i g lg,i h lh⟩

def orientR (p q w : Point R) := (q.1-p.1)*(w.2-p.2)-(w.1-p.1)*(q.2-p.2)

theorem face_pos {r : Point R} (m : Marked T f g h p q w)
    (o : Positive p q w) (v : Positive p q r) : 0 < val h r := by
  have eq : orientR p q w*val h r =
      orientR p q r*val h w + orientR p r w*val h q + orientR r q w*val h p := by
    unfold orientR val;grind
  rw [m.second.2.1,m.first.2.2] at eq
  have hp := OrderedRing.mul_pos v m.third.1
  apply positive_factor o
  unfold orientR at eq
  unfold Positive at *
  grind

theorem read_positive {i j k : Pt} (x : Reads u i p) (y : Reads u j q) (z : Reads u k w)
    (pos : 0 < det (minus j i) (minus k i)) : Positive p q w := by
  have high : 0 < ((det (minus j i) (minus k i):Int):R) := by
    apply Classical.byContradiction
    intro bad
    have low : 0 ≤ -(det (minus j i) (minus k i)) :=
      int_nonneg (R:=R) (by rw [Ring.intCast_neg];grind)
    omega
  have coord {i : Pt} {p : Point R} (r : Reads u i p) :
      (i.1:R)=295147905179352825856*(16*(u:R)+256*p.1+225*p.2) ∧
      (i.2:R)=1180591620717411303424*15*p.2 := by
    simp only [Reads,D] at r;grind
  simp only [det,minus,Ring.intCast_sub,Ring.intCast_mul] at high
  rw [(coord x).1,(coord x).2,(coord y).1,(coord y).2,(coord z).1,(coord z).2] at high
  unfold Positive
  grind

structure Named (T : Tile R) (u : Nat) (a : Tri) : Prop where
  data : ∃ f g h p q w, Marked T f g h p q w ∧ Positive p q w ∧
    Reads u a.1 p ∧ Reads u a.2.1 q ∧ Reads u a.2.2 w

omit [OrderedRing R] in
theorem read_vertex (n : Named T u a) {v : Pt} (mem : v ∈ verts a) :
    ∃ r, Reads u v r ∧ Closed T r := by
  obtain ⟨_,_,_,p,q,w,m,_,x,y,z⟩ := n.data
  simp [verts] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨p,x,m.cycle.cycle.closed_second⟩
  · exact ⟨q,y,m.closed_second⟩
  exact ⟨w,z,m.cycle.closed_second⟩

theorem cross_entry (n : Named T u a) (l : Named V u b) (test : crosses a b = true) :
    Enters T V := by
  obtain ⟨f,g,h,p,q,w,m,o,x,y,z⟩ := n.data
  have step {p q w : Point R} {f g h : Face R} {i j : Pt}
      (mk : Marked T f g h p q w) (ok : Positive p q w) (s : Reads u i p) (t : Reads u j q)
      (ij : (i,j) ∈ pairs a) : ∃ r, 0 < val h r ∧ Closed V r := by
    obtain ⟨d,mem,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp test _ ij)
    obtain ⟨r,rr,c⟩ := read_vertex l mem
    exact ⟨r,face_pos mk ok (read_positive s t rr (of_decide_eq_true e)),c⟩
  intro d hd
  rcases (m.faces d).mp hd with rfl|rfl|rfl
  · exact step m.cycle (by unfold Positive at *;grind) y z (by simp [pairs])
  · exact step m.cycle.cycle (by unfold Positive at *;grind) z x (by simp [pairs])
  exact step m o x y (by simp [pairs])

end Trace423
