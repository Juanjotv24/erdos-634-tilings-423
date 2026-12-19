import BoundaryBlock

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
variable {r s : Point R}

/-- Intersect a segment with the line of a violated strict inequality. -/
theorem hit_line (low : val f p ≤ 0) (high : 0 < val f q) :
    ∃ r, val f r=0 ∧ (∀ l, val l p=0 → val l q=0 → val l r=0) ∧
      ∀ l, 0 < val l p → 0 < val l q → 0 < val l r := by
  let d := val f q-val f p
  have pos : 0 < d := by unfold d;grind
  have eq := Field.mul_inv_cancel (a:=d) (by grind)
  let t := d⁻¹*(-val f p)
  have et : d*t = -val f p := by unfold t;rw [← Semiring.mul_assoc,eq];grind
  have sm : 0 < 1-t := positive_factor pos (by unfold d at *;grind)
  have ge : 0 ≤ t := (signs_scale pos).1.mp (by grind)
  refine ⟨blend p q t,?_,?_,?_⟩
  · rw [blend_val];unfold d at et;grind
  · intro l a b;rw [blend_val,a,b];grind
  intro l a b;rw [blend_val]
  have := OrderedRing.mul_pos sm a
  have := OrderedRing.mul_nonneg ge (Std.le_of_lt b)
  grind

theorem perturb (atLine : val f p=0) (better : 0 < val f q) (old : Inside T p) :
    ∃ r, Inside T r ∧ 0 < val f r ∧ ∀ l, val l p=0 → val l q=0 → val l r=0 := by
  have stay : Soon fun t => Inside T (blend p q t) := by
    apply eventually_all T (fun l t => 0 < val l (blend p q t))
    intro l hl
    apply (affine_pos (val l q - val l p) (old l hl)).mono
    intro t pos;rw [blend_val];grind
  obtain ⟨t,ht,i⟩ := stay.sample
  refine ⟨_,i,?_,?_⟩
  · rw [blend_val,atLine];have := OrderedRing.mul_pos ht better;grind
  intro l a b;rw [blend_val,a,b];grind

theorem cancel_mul {a b : R} (n : a ≠ 0) (e : a*b=0) : b=0 := by
  by_cases pos : 0 < a
  · exact zero_right pos e
  exact zero_right (show 0 < -a by grind) (by grind)

/-- Two lines that meet and differ have a unique intersection. -/
theorem unique_hit (pf : val f p=0) (pg : val g p=0)
    (qf : val f q=0) (qg : val g q=0) (sf : val f s=0) (sg : 0 < val g s)
    (rf : 0 < val f r) : p=q := by
  have nd : f.x*g.y-f.y*g.x ≠ 0 := by
    intro eq
    have x : f.x=0 := cancel_mul (a:=val g s) (by grind) (by
      have one : f.x*val g s =
          f.x*val g p+g.x*(val f s-val f p)+(f.x*g.y-f.y*g.x)*(s.2-p.2) := by
        unfold val;grind
      rw [pg,sf,pf,eq] at one;grind)
    have y : f.y=0 := cancel_mul (a:=val g s) (by grind) (by
      have one : f.y*val g s =
          f.y*val g p+g.y*(val f s-val f p)-(f.x*g.y-f.y*g.x)*(s.1-p.1) := by
        unfold val;grind
      rw [pg,sf,pf,eq] at one;grind)
    simp only [val,x,y] at pf rf;grind
  have dx : (f.x*g.y-f.y*g.x)*(p.1-q.1) =
      g.y*(val f p-val f q)-f.y*(val g p-val g q) := by unfold val;grind
  have dy : (f.x*g.y-f.y*g.x)*(p.2-q.2) =
      f.x*(val g p-val g q)-g.x*(val f p-val f q) := by unfold val;grind
  rw [pf,pg,qf,qg] at dx dy
  have := cancel_mul nd (b:=p.1-q.1) (by grind)
  have := cancel_mul nd (b:=p.2-q.2) (by grind)
  exact Prod.ext (by grind) (by grind)

theorem line_helly (z : val f p=0) (rise : 0 < val f q)
    (pairs : ∀ g ∈ T, ∀ h ∈ T, ∃ s, val f s=0 ∧ 0 < val g s ∧ 0 < val h s) :
    ∃ r, val f r=0 ∧ Inside T r := by
  induction T with
  | nil => exact ⟨p,z,by simp [Inside]⟩
  | cons g T ih =>
    obtain ⟨x,fx,inside⟩ := ih (fun a ha b hb =>
      pairs a (by simp [ha]) b (by simp [hb]))
    by_cases ok : 0 < val g x
    · exact ⟨x,fx,by simp [Inside] at *;grind⟩
    obtain ⟨s,fs,gs,_⟩ := pairs g (by simp) g (by simp)
    obtain ⟨y,gy,keep,_⟩ := hit_line (Std.not_lt.mp ok) gs
    have fy := keep f fx fs
    have iy : Inside T y := by
      intro h lh
      obtain ⟨t,ft,gt,ht⟩ := pairs g (by simp) h (by simp [lh])
      obtain ⟨v,gv,keep',yes⟩ := hit_line (Std.not_lt.mp ok) gt
      rw [unique_hit fy gy (keep' f fx ft) gv fs gs rise]
      exact yes h (inside h lh) ht
    obtain ⟨w,iw,gw,keepw⟩ := perturb gy gs iy
    exact ⟨w,keepw f fy fs,by simp [Inside] at *;grind⟩

/-- Helly's theorem for finite families of strict affine inequalities. -/
theorem plane_helly (triples : ∀ f ∈ T, ∀ g ∈ T, ∀ h ∈ T,
    ∃ s, 0 < val f s ∧ 0 < val g s ∧ 0 < val h s) : ∃ r, Inside T r := by
  induction T with
  | nil => exact ⟨(0,0),by simp [Inside]⟩
  | cons f T ih =>
    obtain ⟨x,i⟩ := ih (fun l a m b n c =>
      triples l (by simp [a]) m (by simp [b]) n (by simp [c]))
    by_cases ok : 0 < val f x
    · exact ⟨x,by simp [Inside] at *;grind⟩
    obtain ⟨s,fs,_⟩ := triples f (by simp) f (by simp) f (by simp)
    obtain ⟨y,fy,_⟩ := hit_line (Std.not_lt.mp ok) fs
    have pairs : ∀ g ∈ T, ∀ h ∈ T, ∃ r, val f r=0 ∧ 0 < val g r ∧ 0 < val h r := by
      intro g lg h lh
      obtain ⟨t,ft,gt,ht⟩ := triples f (by simp) g (by simp [lg]) h (by simp [lh])
      obtain ⟨v,fv,_,keep⟩ := hit_line (Std.not_lt.mp ok) ft
      exact ⟨v,fv,keep g (i g lg) gt,keep h (i h lh) ht⟩
    obtain ⟨v,fv,iv⟩ := line_helly fy fs pairs
    obtain ⟨w,iw,fw,_⟩ := perturb fv fs iv
    exact ⟨w,by simp [Inside] at *;grind⟩

end Trace423
