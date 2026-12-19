import EndpointBalance

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
variable {v n : Point R} {A B C : Tile R}

theorem tip_faces (tip : Tip T p v n) :
    ∃ h ∈ T, ∃ g ∈ T, val h p=0 ∧ slope h v=0 ∧ 0 < slope h n ∧
      val g p=0 ∧ 0 < slope g v := by
  have one : ∃ h ∈ T, val h p=0 ∧ slope h v=0 ∧ 0 < slope h n := by
    apply Classical.byContradiction
    intro no
    apply tip.2.1
    intro l hl
    have := tip.1 l hl
    have ban : ¬ (val l p=0 ∧ slope l v=0 ∧ 0 < slope l n) :=
      fun c => no ⟨l,hl,c⟩
    unfold SideTest at *;grind
  have two : ∃ g ∈ T, val g p=0 ∧ 0 < slope g v := by
    apply Classical.byContradiction
    intro no
    apply tip.2.2
    intro l hl
    have := tip.1 l hl
    have ban : ¬ (val l p=0 ∧ 0 < slope l v) := fun c => no ⟨l,hl,c⟩
    unfold SideTest at *
    rw [slope_back];grind
  obtain ⟨h,lh,x,y,z⟩ := one
  obtain ⟨g,lg,b,c⟩ := two
  exact ⟨h,lh,g,lg,x,y,z,b,c⟩

theorem on_ray (m : Marked T f g h p q w) (flat : slope h v=0)
    (inc : 0 < slope g v) : ∃ t : R, 0<t ∧ q = move p v t := by
  let t := (slope g v)⁻¹*val g q
  have eq : slope g v*t=val g q := by
    unfold t;rw [← Semiring.mul_assoc,Field.mul_inv_cancel (by grind)];grind
  have pos : 0 < t := positive_factor inc (by have := m.second.1;grind)
  let r := move p v t
  have hr : val h r=0 := by unfold r;rw [travel,m.first.2.2,flat];grind
  have gr : val g r=val g q := by unfold r;rw [travel,m.first.2.1];grind
  let j : Face R := ⟨-g.x,-g.y,val g q-g.z⟩
  have jj (x : Point R) : val j x=val g q-val g x := by simp only [j,val];grind
  exact ⟨t,pos,unique_hit m.second.2.1 (g:=j) (by rw [jj];grind) hr
    (by rw [jj,gr];grind) m.first.2.2 (by rw [jj,m.first.2.1];have := m.second.1;grind)
    m.third.1⟩

theorem tip_ray (sh : Shape tileSize T) (tip : Tip T p v n) :
    ∃ t : R, 0<t ∧ ∃ w f g h, Marked T f g h p (move p v t) w ∧
      Sizes tileSize p (move p v t) w ∧ 0 < slope h n := by
  obtain ⟨h,lh,g,lg,hz,flat,rise,gz,inc⟩ := tip_faces tip
  obtain ⟨f,w,q,r,m,sz⟩ := choose_sizes sh lh lg (by rintro rfl;grind)
  have := unique_hit hz gz m.third.2.1 m.third.2.2 m.second.2.2 m.second.1 m.first.1
  subst r
  obtain ⟨t,pos,rfl⟩ := on_ray m.flip.cycle flat inc
  exact ⟨t,pos,w,f,g,h,m.flip.cycle,sz,rise⟩

theorem ray_flat (m : Marked T f g h p (move p v t) w) (pos : 0<t) :
    slope h v=0 ∧ 0 < slope g v := by
  have a := m.second.2.1
  have b := m.second.1
  rw [travel,m.first.2.2] at a
  rw [travel,m.first.2.1] at b
  exact ⟨zero_right pos (by grind),positive_factor pos (by grind)⟩

theorem ray_tip (m : Marked T f g h p (move p v t) w) (pos : 0<t)
    (rise : 0 < slope h n) : Tip T p v n := by
  obtain ⟨flat,inc⟩ := ray_flat m pos
  refine ⟨?_,?_,?_⟩
  · intro l hl
    rcases (m.faces l).mp hl with rfl|rfl|rfl
    · exact .inl m.first.1
    · exact .inr ⟨m.first.2.1,.inl inc⟩
    exact .inr ⟨m.first.2.2,.inr ⟨flat,rise⟩⟩
  · intro bad
    have := bad h ((m.faces h).mpr (by simp))
    simp only [SideTest,slope_back,m.first.2.2,flat] at this;grind
  intro bad
  have := bad g ((m.faces g).mpr (by simp))
  simp only [SideTest,slope_back,m.first.2.1] at this;grind

theorem ray_sign (m : Marked T f g h p (move p v t) w) (pos : 0<t) :
    orientR p (move p v t) w * slope h n =
      Seam.det v n * (t*val h w) := by
  have flat := (ray_flat m pos).1
  have id : orientR p (move p v t) w * slope h n =
      Seam.det v n * (t*(val h w-val h p)) -
      slope h v * (t*((w.1-p.1)*n.2-(w.2-p.2)*n.1)) := by
    simp only [orientR,move,slope,Seam.det,val];grind
  rw [id,flat,m.first.2.2];grind

theorem regular_det (ne : Seam.det v n ≠ 0) : RegularPair v n := by
  intro l non flat z
  have x : l.x*Seam.det v n = slope l v*n.2 - slope l n*v.2 := by
    unfold Seam.det slope;grind
  have y : l.y*Seam.det v n = slope l n*v.1 - slope l v*n.1 := by
    unfold Seam.det slope;grind
  have := cancel_mul ne (b:=l.x) (by grind)
  have := cancel_mul ne (b:=l.y) (by grind)
  grind

end Trace423
