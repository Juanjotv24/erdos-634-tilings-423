import ReadTrap

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K t : R} {p q w : Point R} {T : Tile R} {f g h : Face R}

/-- Pull the three labelled faces back through the isometry of the left bank. -/
theorem unmark (m : Marked (sideTile T) f g h p q w) :
    ∃ a b c, Marked T a b c (undo p) (undo q) (undo w) := by
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ((m.faces f).mpr (by simp))
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp ((m.faces g).mpr (by simp))
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp ((m.faces h).mpr (by simp))
  have inj (l j : Face R) (e : sideFace l = sideFace j) : l = j := by
    cases l; cases j; simp only [sideFace,Face.mk.injEq] at *; grind
  refine ⟨a,b,c,?_,?_,?_,?_⟩
  · intro l
    constructor
    · intro ml
      rcases (m.faces (sideFace l)).mp (List.mem_map.mpr ⟨l,ml,rfl⟩) with e|e|e
      · exact .inl (inj _ _ e)
      · exact .inr (.inl (inj _ _ e))
      · exact .inr (.inr (inj _ _ e))
    · grind
  · simpa only [side_val] using m.first
  · simpa only [side_val] using m.second
  · simpa only [side_val] using m.third

theorem data_left (a : AtSide fixed T (O R) horizontal t w f g h) :
    t*w.2=1 ∧
    ((15*t=4 ∧ (120*w.1 = -480 ∨ 120*w.1 = -418)) ∨
     (15*t=16 ∧ (480*w.1 = -418 ∨ 480*w.1=0)) ∨ 15*t=15) := by
  have pos := a.full.pos
  have sz := a.sizes
  have high := a.higher
  have q : move (O R) horizontal t = (t,0) := by
    simp only [move,O,horizontal,Prod.mk.injEq];grind
  rw [q] at sz
  have e := sizes_gram sz
  rw [determinant_formula] at e
  have grampos : 0 < gram (A R fixed) (B R fixed) (C R fixed) := by
    simp only [gram,A,B,C,fixed,sq];grind
  have H := zero_right grampos (b:=sq (Seam.det (t,0) w)-1) (by grind)
  have one : t*w.2=1 := by
    apply sq_unique (OrderedRing.mul_pos pos (by simp only [O] at high;grind)) (by grind)
    simp only [Seam.det,sq] at H ⊢;grind
  refine ⟨one,?_⟩
  obtain ⟨aa,bb,cc⟩ : A R fixed=16 ∧ B R fixed=225 ∧ C R fixed=256 := by
    simp only [A,B,C,sq,fixed];grind
  simp only [Sizes,Pair,aa,bb,cc] at sz
  have norm : distance2 fixed (O R) (t,0) = sq (15*t) := by
    simp only [O,distance2,sq,fixed];grind
  have dot : distance2 fixed (O R) (t,0) + distance2 fixed (O R) w -
      distance2 fixed (t,0) w = 450*t*w.1 + 465 := by
    simp only [O,distance2,sq,fixed];grind
  have sp : 0 < 15*t := by grind
  rcases sz with ⟨l,pair⟩|⟨l,pair⟩|⟨l,pair⟩
  · have : 15*t=4 := sq_unique sp (by grind) (by unfold sq at *;grind)
    grind
  · have : 15*t=15 := sq_unique sp (by grind) (by unfold sq at *;grind)
    grind
  · have : 15*t=16 := sq_unique sp (by grind) (by unfold sq at *;grind)
    grind

def entries (u : Nat) : List Tri :=
  let p := grid u 0 0
  [(p,plus p (17708874310761169551360,4722366482869645213696),plus p (-34310943977099766005760,66408278665354385817600)),
   (p,plus p (17708874310761169551360,4722366482869645213696),plus p (0,75557863725914323419136)),
   (p,plus p (70835497243044678205440,18889465931478580854784),plus p (0,18889465931478580854784)),
   (p,plus p (70835497243044678205440,18889465931478580854784),plus p (57830542671079444316160,34310943977099766005760))]

theorem entries_eq (u : Nat) : bank u = entries u := by rfl

theorem read_left (a : AtSide fixed (sideTile T) (O R) horizontal t w f g h)
    (lt : T ∈ L) (non : 15*t ≠ 15) (u : Nat) :
    ∃ b ∈ bank u, Seen L u b := by
  obtain ⟨prod,alt⟩ := data_left a
  obtain ⟨i,j,k,m⟩ := unmark a.marked.flip.cycle
  have pos : Positive (undo (O R)) (undo (move (O R) horizontal t)) (undo w) := by
    simp only [Positive,undo,O,move,horizontal];grind
  have sh := shear_eq R
  rw [entries_eq]
  unfold entries
  rcases alt with ⟨e,l|l⟩|⟨e,l|l⟩|bad
  · refine ⟨_,List.mem_cons_self,Or.inr ⟨T,lt,i,j,k,_,_,_,m,pos,?_,?_,?_⟩⟩
    have wy : 4*w.2=15 := by grind
    have sy : 4*(shear R*w.2)=31 := by grind
    all_goals
      simp only [Reads,plus,grid,D,O,undo,move,horizontal,
        Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast]
      grind
  · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self),Or.inr ⟨T,lt,i,j,k,_,_,_,m,pos,?_,?_,?_⟩⟩
    have wy : 4*w.2=15 := by grind
    have sy : 4*(shear R*w.2)=31 := by grind
    all_goals
      simp only [Reads,plus,grid,D,O,undo,move,horizontal,
        Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast]
      grind
  · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)),Or.inr ⟨T,lt,i,j,k,_,_,_,m,pos,?_,?_,?_⟩⟩
    have wy : 16*w.2=15 := by grind
    have sy : 16*(shear R*w.2)=31 := by grind
    all_goals
      simp only [Reads,plus,grid,D,O,undo,move,horizontal,
        Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast]
      grind
  · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))),Or.inr ⟨T,lt,i,j,k,_,_,_,m,pos,?_,?_,?_⟩⟩
    have wy : 16*w.2=15 := by grind
    have sy : 16*(shear R*w.2)=31 := by grind
    all_goals
      simp only [Reads,plus,grid,D,O,undo,move,horizontal,
        Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast]
      grind
  · contradiction


theorem opposite_read (a : Tiled L (u:R) K) (pu : 0 < (u:R))
    (no : NoFifteen L) (patch : Patch L 5 1) :
    ∃ b ∈ bank u, Seen L u b := by
  have one : GridH L 1 :=
    ⟨fun i j r h => patch.1 i j r (by omega),fun i j r h => patch.2 i j r (by omega)⟩
  have sup := wall_supply a pu one (wall_bound a one (by decide))
  obtain ⟨word,walk,ge,_⟩ := reach (side_pack a.pack) sup 0 (wall_cut a)
  cases word with
  | nil => simp [span,fixed] at ge
  | cons e xs =>
    have ne : e ≠ Edge.b := by rintro rfl;exact no walk.1
    obtain ⟨V,lv,full⟩ := walk.1
    have zero : point (wall R) 0 = O R := by
      simp only [wall_point,dist,Semiring.natCast_zero,O,Prod.mk.injEq];grind
    have cut := wall_cut a
    unfold Cut at cut
    rw [zero] at cut full
    have shape := side_shapes a.shape V lv
    have reg : Regular (sideList L) horizontal :=
      fun U lu => (side_shapes a.shape U lu).regular_one (.inl rfl) U (by simp)
    have start := Rim.endpoint reg lv (full_rim full) cut
    obtain ⟨t,w,f,g,h,m⟩ := at_start shape (.inl rfl) start
    have eq := same_end m.full full
    subst t
    obtain ⟨U,lu,rfl⟩ := List.mem_map.mp lv
    apply read_left m lu _ u
    rw [wall_distance]
    cases e <;> simp only [length,fixed] <;> grind

end Trace423
