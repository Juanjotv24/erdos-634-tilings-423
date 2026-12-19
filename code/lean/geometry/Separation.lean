import TileHelly

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
variable {i j k : Face R} {r s v : Point R}

theorem first_same (m : Marked T f g h p q w) (n : Marked T f i j r s v) : p=r := by
  have other (d : Face R) (ld : d ∈ T) (zd : val d p=0) : val d r=0 := by
    rcases (n.faces d).mp ld with rfl|rfl|rfl
    · have := m.first.1;grind
    · exact n.first.2.1
    exact n.first.2.2
  exact unique_hit m.first.2.1 m.first.2.2
    (other g ((m.faces g).mpr (by simp)) m.first.2.1)
    (other h ((m.faces h).mpr (by simp)) m.first.2.2)
    m.third.2.2 m.third.1 m.second.1

theorem read_unique {x y : Pt} (a : Reads u x p) (b : Reads u y p) : x=y := by
  unfold Reads at *
  exact Prod.ext (int_equal (R:=R) (by grind)) (int_equal (R:=R) (by grind))

theorem same_first {a b : Tri} (m : Marked T f g h p q w) (n : Marked T f i j r s v)
    (o : Positive p q w) (d : Positive r s v) (x : Reads u a.1 p) (y : Reads u a.2.1 q)
    (z : Reads u a.2.2 w) (x' : Reads u b.1 r) (y' : Reads u b.2.1 s)
    (z' : Reads u b.2.2 v) : a=b := by
  have eq := first_same m n
  subst r
  have ne (f g h : Face R) (p q w : Point R) (m : Marked T f g h p q w) : f≠g := by
    rintro rfl;have := m.first;grind
  have alt : (g=i ∧ h=j) ∨ (g=j ∧ h=i) := by
    have := (n.faces g).mp ((m.faces g).mpr (by simp))
    have := (n.faces h).mp ((m.faces h).mpr (by simp))
    have := ne _ _ _ _ _ _ m
    have := ne _ _ _ _ _ _ m.flip
    have := ne _ _ _ _ _ _ m.cycle
    grind
  rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have := first_same m.cycle n.cycle
    have := first_same m.cycle.cycle n.cycle.cycle
    subst s;subst v
    exact Prod.ext (read_unique x x') (Prod.ext (read_unique y y') (read_unique z z'))
  have := first_same m.cycle n.flip.cycle
  have := first_same m.cycle.cycle n.flip.cycle.cycle
  subst s;subst v
  unfold Positive at *;grind

theorem named_same (a' : Named T u a) (b' : Named T u b) : same a b = true := by
  obtain ⟨f,g,h,p,q,w,m,o,x,y,z⟩ := a'.data
  obtain ⟨i,j,k,r,s,v,n,d,X,Y,Z⟩ := b'.data
  simp only [same,Bool.or_eq_true,beq_iff_eq]
  rcases (n.faces f).mp ((m.faces f).mpr (by simp)) with rfl|rfl|rfl
  · exact .inl (.inl (same_first m n o d x y z X Y Z))
  · exact .inl (.inr (same_first m n.cycle o (by unfold Positive at *;grind) x y z Y Z X))
  exact .inr (same_first m n.cycle.cycle o (by unfold Positive at *;grind) x y z Z X Y)

theorem separated (til : Tiled L (u:R) K) : Separated L u := by
  intro a b ya yb
  apply Bool.eq_false_iff.mpr
  intro clash'
  simp only [clash,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at clash'
  obtain ⟨⟨⟨⟨ne,ne'⟩,diff⟩,ab⟩,ba⟩ := clash'
  rcases ya with eq|⟨T,lt,m⟩
  · contradiction
  rcases yb with eq|⟨V,lv,n⟩
  · contradiction
  have x : Named T u a := ⟨m⟩
  have y : Named V u b := ⟨n⟩
  obtain ⟨p,i,j⟩ := two_way (cross_entry x y ab) (cross_entry y x ba)
    (til.shape T lt).solid (til.shape V lv).solid
  have eq := til.pack _ lt _ lv p i j
  subst V
  have := named_same x y
  grind

theorem h4_response {J : R} (a : Dissection423 L J)
    (resp : ∀ M (u : Nat) K, Rechart L M → Tiled M (u:R) K → NoFifteen M →
      u ∈ Block.trapezoids → Trap M 5 1 0 → Responds M u) :
    ∃ M, Rechart L M ∧ GridH M 4 := by
  apply h4 a
  intro M u K own til no mem trap
  exact with_cuts til trap (separated til) (resp M u K own til no mem trap)

end Trace423
