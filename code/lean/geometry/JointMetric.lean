import JointFan

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

variable {z b u : R}

theorem spin_dist (p q : Point R) :
    distance2 fixed (unspin p) (unspin q) =
      225*sq (q.1-p.1) + 256*sq (q.2-p.2) - 465*(q.1-p.1)*(q.2-p.2) := by
  have eq (v : Point R) : unspin v = across (-v.2,v.1) := by
    simp only [unspin,across,Prod.mk.injEq];grind
  rw [eq,eq q,side_metric,translated]
  unfold sq;grind

/-- Twice the scalar product is 465, 47 or -15 for alpha, beta
    or gamma. The signed determinant in the fan chart is always 1. -/
theorem Blade.turn (a : Blade L z b T f g h w) :
    ∃ c : R, (c=465 ∨ (c=47 ∧ (b≠1 ∨ z≠0)) ∨ c= -15) ∧
      (465+c-512*z)*w.2 = (450+(c-465)*z)*w.1 := by
  let q := unspin (b,z*b)
  let r := unspin w
  let c := dbl fixed q r
  have sz : Sizes fixed (O R) q r := a.sizes
  have pos : 0 < det q r := by
    have := OrderedRing.mul_pos a.pos a.above
    simp only [det,q,r,unspin];grind
  have e := sizes_gram sz
  rw [determinant_formula] at e
  have grampos : 0 < gram (A R fixed) (B R fixed) (C R fixed) := by
    simp only [gram,A,B,C,fixed,sq];grind
  have H := zero_right grampos (b:=sq (det q r)-1) (by grind)
  have one : det q r = 1 := sq_unique pos (by grind) (by unfold sq at *;grind)
  have equiv : c=465 ∨ (c=47 ∧ (b≠1 ∨ z≠0)) ∨ c= -15 := by
    have ex : z=0 → b=1 → distance2 fixed (O R) q = 225 := by
      intro ez eb;unfold q;rw [ez,eb]
      simp only [distance2,O,unspin,fixed,sq];grind
    obtain ⟨aa,bb,cc⟩ : A R fixed=16 ∧ B R fixed=225 ∧ C R fixed=256 := by
      simp only [A,B,C,sq,fixed];grind
    simp only [Sizes,Pair,aa,bb,cc] at sz
    unfold c dbl;grind
  refine ⟨c,equiv,?_⟩
  have formula : c = 450*b*w.1 + 512*(z*b)*w.2 - 465*(b*w.2+z*b*w.1) := by
    have o : O R = unspin (O R) := by simp only [unspin,O,Prod.mk.injEq];grind
    unfold c dbl q r
    rw [o,spin_dist,spin_dist,spin_dist]
    simp only [sq,O];grind
  have area : b*w.2-z*b*w.1 = 1 := by simp only [q,r,det,unspin] at one;grind
  have prod : c*(b*w.2-z*b*w.1) = c := by rw [area];grind
  have := zero_right a.pos (b:=(465+c-512*z)*w.2 - (450+(c-465)*z)*w.1)
    (by grind)
  grind

theorem first_blade (a : Tiled L U K) (bad : Piece (sideList L) (wall R) fixed 0 .b) :
    ∃ T f g h w, Blade L 0 1 T f g h w := by
  obtain ⟨V,lv,full⟩ := bad
  have zero : point (wall R) 0 = O R := by
    simp only [wall_point,dist,Semiring.natCast_zero,O,Prod.mk.injEq];grind
  have eq : dist (wall R) (length fixed .b) = 1 := (bankFrame R).stepB
  have cut := wall_cut a
  unfold Cut at cut
  rw [zero] at cut
  rw [zero,eq] at full
  have shape := side_shapes a.shape V lv
  have reg : Regular (sideList L) horizontal :=
    fun T lt => (side_shapes a.shape T lt).regular_one (.inl rfl) T (by simp)
  have start := Rim.endpoint reg lv (full_rim full) cut
  obtain ⟨t,w,f,g,h,u⟩ := at_start shape (.inl rfl) start
  have one := same_end u.full full
  subst t
  have m := spin_mark u.marked
  have eq0 : spin (O R) = O R := by simp only [O,spin,Prod.mk.injEq];grind
  have eq1 : spin (move (O R) horizontal 1) = (1,0*1) := by
    simp only [O,spin,move,horizontal,Prod.mk.injEq];grind
  rw [eq0,eq1] at m
  have mem : wheel V ∈ fan L := List.mem_map.mpr ⟨V,lv,rfl⟩
  refine ⟨_,_,_,_,_,mem,m,?_,OrderedRing.zero_lt_one,
    fan_fits a mem m.cycle.cycle.closed_second,?_,?_⟩
  · rw [← eq1,sp_inv,sp_inv];exact u.sizes
  · have := u.higher;simp only [spin,O] at this ⊢;grind
  have := u.inc
  simp only [slope,pivot,horizontal,ray] at this ⊢;grind

end Forced
