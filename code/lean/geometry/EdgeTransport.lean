import FullBase

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

theorem at_marked (sh : Shape tileSize T)
    (m : Marked T f g h w (move p horizontal t) p)
    (sz : Sizes tileSize p (move p horizontal t) w)
    (pos : 0 < t) (high : p.2 < w.2) : AtSide tileSize T p horizontal t w f g h := by
  obtain ⟨i,j,k⟩ := m.third
  obtain ⟨l,r,s⟩ := m.second
  have flat : slope f horizontal = 0 := by
    rw [travel,j] at s
    exact zero_right pos (by grind)
  have rise : 0 < slope f up := by
    have := m.first.1
    have zero : f.x=0 := by simp only [slope,horizontal] at flat;grind
    apply positive_factor (show 0<w.2-p.2 by grind)
    simp only [slope,up,val,zero] at this j ⊢;grind
  have inc : 0 < slope g horizontal := by
    rw [travel,k] at l;exact positive_factor pos (by grind)
  have neg : slope h horizontal < 0 := by
    rw [travel] at r
    have := positive_factor pos (a:=-slope h horizontal) (by grind);grind
  have lf := (m.faces f).mpr (by simp)
  refine ⟨m,sz,flat,rise,inc,neg,pos,m.cycle.closed_second,m.closed_second,
    ⟨f,lf,j,flat⟩,⟨h,(m.faces h).mpr (by simp),m.second.2.1,neg⟩,?_⟩
  exact above_line sh (.inl rfl) lf j flat rise

theorem normalized_shape (sh : Shape tileSize T) : Shape tileSize (rewriteTile T) := by
  rcases (rewrite_spec T).2 with ⟨x,y,eq|eq⟩|eq
  · rw [eq];exact direct_shape _ _ _
  · rw [eq];exact inverse_shape _ _ _
  · rw [eq];exact sh

theorem base_normal (sh : Shape tileSize T) (at0 : p.2=0)
    (bottom : ∀ q, Closed T q → 0 ≤ q.2)
    (a : AtSide tileSize T p horizontal t w f g h) :
    ∃ f g h, AtSide tileSize (rewriteTile T) p horizontal t w f g h := by
  have same := (rewrite_spec T).1
  have contain := (same.1 _).mp a.full.left
  have right := (same.1 _).mp a.full.right
  have top := (same.1 _).mp a.marked.cycle.cycle.closed_second
  have pos := a.full.pos
  have sz := a.sizes
  have high := a.higher
  have det := (h_data a).1
  have shape := normalized_shape sh
  rcases (rewrite_spec T).2 with ⟨x,y,eq|eq⟩|eq
  · have all (r : R) (lo : x ≤ r) (hi : r ≤ x+1) : Closed T (r,y) := by
      apply (same.1 _).mpr;rw [eq];simp only [Closed,direct,List.forall_mem_cons,val];grind
    have low := bottom _ (all x (by grind) (by grind))
    rw [eq] at contain right top shape ⊢
    simp only [Closed,direct,List.forall_mem_cons,val,move,horizontal] at contain right top
    have ey : y=0 := by grind
    have left := (all x (by grind) (by grind)) g ((a.marked.faces g).mpr (by simp))
    have endp := (all (x+1) (by grind) (by grind)) h ((a.marked.faces h).mpr (by simp))
    have gz := a.marked.third.2.2
    have hz := a.marked.second.2.1
    have gi := a.inc
    have hn := a.neg
    have px : p.1=x := by
      by_cases bad : x < p.1
      · have := OrderedRing.mul_pos gi (show 0 < p.1-x by grind)
        simp only [val,at0,ey,slope,horizontal] at this gz left;grind
      grind
    have one : t=1 := by
      by_cases bad : t<1
      · have := OrderedRing.mul_pos (show 0 < -slope h horizontal by grind) (show 0<1-t by grind)
        simp only [val,move,horizontal,at0,ey,px,slope] at this hz endp;grind
      grind
    have wx : w.1=x := by grind
    have wy : w.2=y+1 := by grind
    refine ⟨⟨0,1,-y⟩,⟨1,0,-x⟩,⟨-1,-1,x+y+1⟩,at_marked shape ?_ sz pos (by grind)⟩
    constructor
    · intro l;simp only [direct,List.mem_cons,List.not_mem_nil];grind
    all_goals simp only [val,move,horizontal,px,wx,wy,at0,one];grind
  · have low := bottom (x+1,y) ((same.1 _).mpr (by
      rw [eq];simp only [Closed,inverse,List.forall_mem_cons,val];grind))
    rw [eq] at contain right
    simp only [Closed,inverse,List.forall_mem_cons,val,move,horizontal] at contain right;grind
  rw [eq];exact ⟨_,_,_,a⟩

end Forced
