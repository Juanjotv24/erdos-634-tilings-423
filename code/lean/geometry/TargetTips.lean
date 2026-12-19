import TipReply

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
variable {v n : Point R} {A B C : Tile R}
variable {d i j l : Pt} {k b₁ b₂ : Int} {r : Point R}
variable {c : Anchor}

def shell (U K : R) : Tile R := [⟨-1,-1,K⟩,⟨0,1,0⟩,⟨256,209,16*U⟩]

theorem shell_partition (til : Tiled L U K) (ne : Seam.det v n ≠ 0) :
    Corners L (shell U K) p v n := by
  apply all_corners (regular_det ne) til.shape
  · intro l hl
    simp [shell] at hl
    rcases hl with rfl|rfl|rfl <;> dsimp only <;> grind
  intro r
  have eq : Closed (shell U K) r ↔ Target U K r := by
    simp only [Closed,shell,List.forall_mem_cons,List.not_mem_nil,val,Target];grind
  rw [eq]
  exact ⟨til.cover r,fun ⟨T,lt,cl⟩ => til.inside T lt r cl⟩

def Clockwise (V : Tile R) (u : Nat) (a : Tri) :=
  ∃ f g h p q w, Marked V f g h p q w ∧ orientR p q w < 0 ∧
    Reads u a.1 p ∧ Reads u a.2.1 q ∧ Reads u a.2.2 w

theorem outer_clock (til : Tiled L (u:R) K) : Clockwise (shell (u:R) K) u outer := by
  let s := -(u:R)*(F R).db
  have e : 16*s= -(u:R) := by have := scale16 R;unfold s;grind
  have b := til.base
  refine ⟨⟨-1,-1,K⟩,⟨0,1,0⟩,⟨256,209,16*(u:R)⟩,(s,0),(K-48,48),(K,0),?_,?_,?_,?_,?_⟩
  · constructor
    · simp [shell]
    all_goals simp only [val];grind
  · unfold orientR;grind
  all_goals simp only [Reads,outer,D,Ring.intCast_mul];grind

theorem parallel_test (x : Reads u i p) (y : Reads u j (move p v t)) (d : Along c v) :
    det (minus j i) c.v = 0 := by
  apply int_equal (R:=R)
  have f : ((j.1:R)-(i.1:R))=295147905179352825856*(256*v.1+225*v.2)*t ∧
      ((j.2:R)-(i.2:R))=1180591620717411303424*15*v.2*t := by
    simp only [Reads,D,move] at x y;grind
  simp only [det,minus,Ring.intCast_sub,Ring.intCast_mul]
  rw [f.1,f.2]
  rcases d with d|d
  · have g : (c.v.1:R)=295147905179352825856*(256*v.1+225*v.2) ∧
        (c.v.2:R)=1180591620717411303424*15*v.2 := by
      simp only [Reads,D] at d;grind
    rw [g.1,g.2];grind
  have g : (c.v.1:R)= -295147905179352825856*(256*v.1+225*v.2) ∧
        (c.v.2:R)= -1180591620717411303424*15*v.2 := by
    simp only [Reads,D,back] at d;grind
  rw [g.1,g.2];grind

def SourceSign (c : Anchor) (v n : Point R) : Prop :=
  if c.last then Seam.det v n < 0 else 0 < Seam.det v n

theorem cancel_edge (m : Marked V f g h p q w) (x : Reads u i p) (y : Reads u j q)
    (d : Along c v) (sg : SourceSign c v n)
    (hz : val h r=0) (flat : slope h v=0) (rise : 0<slope h n)
    (gz : val g r=0) (inc : 0<slope g v) :
    r=p ∧ det (minus j i) c.v=0 ∧
      (if c.last then orientR p q w < 0 else 0 < orientR p q w) := by
  have eq := unique_hit hz gz m.first.2.2 m.first.2.1 m.second.2.1 m.second.1 m.third.1
  subst r
  obtain ⟨t,pos,rfl⟩ := on_ray m flat inc
  refine ⟨rfl,parallel_test x y d,?_⟩
  have id := ray_sign (n:=n) m pos
  have gt := OrderedRing.mul_pos pos m.third.1
  unfold SourceSign at sg
  split at sg
  · rename_i last
    rw [ite_eq_left last]
    have := OrderedRing.mul_pos (show 0 < -Seam.det v n by grind) gt
    have := positive_factor (a:=-orientR p (move p v t) w) rise (by grind)
    grind
  rename_i last
  rw [ite_eq_right last]
  have := OrderedRing.mul_pos sg gt
  exact positive_factor rise (by grind)

theorem cancel_flat (m : Marked V f g h p q w) (o : orientR p q w < 0)
    (x : Reads u i p) (y : Reads u j q) (ij : (i,j) ∈ pairs outer)
    (rp : Reads u c.p r) (d : Along c v) (sg : SourceSign c v n)
    (hz : val h r=0) (flat : slope h v=0) (rise : 0<slope h n)
    {l : Face R} (ll : l ∈ V) (lz : val l r=0) (inc : 0<slope l v) :
    cancelled c = true := by
  apply List.any_eq_true.mpr
  refine ⟨(i,j),ij,?_⟩
  simp only [Bool.and_eq_true,beq_iff_eq]
  rcases (m.faces l).mp ll with rfl|rfl|rfl
  · obtain ⟨rfl,par,sign⟩ := cancel_edge m.cycle.flip y x d sg hz flat rise lz inc
    have pos : 0 < orientR r p w := by unfold orientR at *;grind
    split at sign
    · grind
    rename_i last
    rw [ite_eq_right last]
    refine ⟨read_unique y rp,?_⟩
    simp only [det,minus] at par ⊢;grind
  · obtain ⟨rfl,par,sign⟩ := cancel_edge m x y d sg hz flat rise lz inc
    split at sign
    · rename_i last
      rw [ite_eq_left last];exact ⟨read_unique x rp,par⟩
    grind
  grind

theorem cancelled_tip (clock : Clockwise V u outer) (tip : Tip V r v n)
    (rp : Reads u c.p r) (d : Along c v) (sg : SourceSign c v n) :
    cancelled c = true := by
  obtain ⟨f,g,h,p,q,w,m,o,x,y,z⟩ := clock
  obtain ⟨a,la,b,lb,hz,flat,rise,lz,inc⟩ := tip_faces tip
  rcases (m.faces a).mp la with rfl|rfl|rfl
  · exact cancel_flat m.cycle (by unfold orientR at *;grind) y z (by simp [pairs])
      rp d sg hz flat rise lb lz inc
  · exact cancel_flat m.cycle.cycle (by unfold orientR at *;grind) z x (by simp [pairs])
      rp d sg hz flat rise lb lz inc
  exact cancel_flat m o x y (by simp [pairs]) rp d sg hz flat rise lb lz inc

end Trace423
