import BlockSelection

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

open Letter
variable {p₀ q₀ l r₀ xs ys : List Letter} {b : Bool}
variable {v₀ : List Bool}

theorem scale16 (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] : 16*(F R).db=1 := by
  have step := (F R).stepB
  change ((16:Nat):R)*(F R).db=1 at step
  grind

theorem read_length (a : AtSide tileSize T p horizontal t w f g h) :
    ∃ m : Letter, 16*t=(m.width:R) ∧ distance2 tileSize (move p horizontal t) w=(m.opposite:R) := by
  obtain ⟨_,_,sz⟩ := h_data a
  have pos := OrderedRing.mul_pos (show (0:R)<16 by grind) a.full.pos
  rcases sz with ⟨len,⟨_,e⟩|⟨_,e⟩⟩|⟨len,⟨_,e⟩|⟨_,e⟩⟩|⟨len,⟨_,e⟩|⟨_,e⟩⟩
  · refine ⟨.right false,?_,?_⟩
    · change 16*t=((4:Nat):R)
      exact sq_unique pos (by grind) (by unfold sq at *;grind)
    change distance2 _ _ _=((225:Nat):R);grind
  · refine ⟨.left false,?_,?_⟩
    · change 16*t=((4:Nat):R)
      exact sq_unique pos (by grind) (by unfold sq at *;grind)
    change distance2 _ _ _=((256:Nat):R);grind
  · refine ⟨.big true,?_,?_⟩
    · change 16*t=((16:Nat):R)
      exact sq_unique pos (by grind) (by unfold sq at *;grind)
    change distance2 _ _ _=((16:Nat):R);grind
  · refine ⟨.big false,?_,?_⟩
    · change 16*t=((16:Nat):R)
      exact sq_unique pos (by grind) (by unfold sq at *;grind)
    change distance2 _ _ _=((225:Nat):R);grind
  · refine ⟨.left true,?_,?_⟩
    · change 16*t=((15:Nat):R)
      exact sq_unique pos (by grind) (by unfold sq at *;grind)
    change distance2 _ _ _=((256:Nat):R);grind
  · refine ⟨.right true,?_,?_⟩
    · change 16*t=((15:Nat):R)
      exact sq_unique pos (by grind) (by unfold sq at *;grind)
    change distance2 _ _ _=((16:Nat):R);grind

theorem corner_scene (a : Tiled L 0 K) : Scene L K := by
  refine ⟨a.pack,a.shape,a.norm,?_,?_⟩
  · intro T lt p cl;obtain ⟨x,y,_⟩ := a.inside T lt p cl;exact ⟨x,y⟩
  intro p hp
  obtain ⟨x,y,z⟩ := hp
  exact a.cover p ⟨y,z,by grind⟩

theorem target_rim (tiles : Tiled L 0 K) (p : Point R) (bottom : p.2 = 0)
    (room : Room K p horizontal) :
    ∃ T ∈ L, Rim T p horizontal := by
  obtain ⟨U,lu,h⟩ := recurrent ((corner_scene tiles).covered room)
  refine ⟨U,lu,?_,h.front,?_⟩
  · rcases h.alternative with ok|line
    · exact ok
    obtain ⟨s,_,inside⟩ := line.sample
    obtain ⟨t,ht,inside'⟩ := (inside.tiny down).sample
    have := (tiles.inside U lu _ (fun l hl => Std.le_of_lt (inside' l hl))).1
    simp only [move,down,horizontal,bottom] at this
    grind
  · obtain ⟨s,_,_,near⟩ := h 1 OrderedRing.zero_lt_one
    obtain ⟨t,ht,_,yes⟩ := near 1 OrderedRing.zero_lt_one
    exact ⟨s,t,ht,yes⟩


theorem read_tail (a : Tiled L 0 K) (i : Nat) (le : i ≤ 141)
    (cut : ¬ Through L (linePoint R i) horizontal) :
    ∃ xs : List Letter, i+wide xs=141 ∧
      ∀ l m r, xs=l++m::r → Displays L (i+wide l) m := by
  by_cases lt : i<141
  · have eq := scale16 R
    have size := a.base
    have small := cast_less (R:=R) lt
    have nonneg := OrderedRing.natCast_nonneg (R:=R) (a:=i)
    have unit : 16*((i:R)*(F R).db)=(i:R) := by grind
    have room : Room K (linePoint R i) horizontal := by
      simp only [Room,linePoint];grind
    obtain ⟨T,ltT,rim⟩ := target_rim a _ rfl room
    have start := Rim.endpoint ((corner_scene a).regular (.inl rfl)) ltT rim cut
    obtain ⟨t,w,f,g,h,u⟩ := at_start (a.shape T ltT) (.inl rfl) start
    obtain ⟨m,len,opp⟩ := read_length u
    have ep : move (linePoint R i) horizontal t=linePoint R (i+m.width) := by
      simp only [move,linePoint,horizontal,Semiring.natCast_add,Prod.mk.injEq];grind
    have next : i+m.width ≤ 141 := by
      by_cases good : i+m.width ≤ 141
      · exact good
      have bad := cast_less (R:=R) (show 141<i+m.width by omega)
      rw [Semiring.natCast_add] at bad
      have endpt := (a.inside _ ltT _ u.full.right).2.1
      simp only [move,horizontal,linePoint] at endpt;grind
    have c := u.full.terminal a.pack ltT
    rw [ep] at c
    obtain ⟨xs,width,data⟩ := read_tail a _ next c
    refine ⟨m::xs,by rw [wide_cons];omega,?_⟩
    intro l y r e
    cases l with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at e
      rw [← e.1,show wide []=0 by rfl,Nat.add_zero]
      exact ⟨T,ltT,t,w,f,g,h,u,len,opp⟩
    | cons x l =>
      simp only [List.cons_append,List.cons.injEq] at e
      rw [wide_cons,← e.1,← Nat.add_assoc]
      exact data _ _ _ e.2
  exact ⟨[],by rw [show wide []=0 by rfl];omega,by intro l m r e;simp at e⟩
termination_by 141-i
decreasing_by have := m.width_pos;omega

theorem read_base (a : Tiled L 0 K) : ∃ xs, wide xs=141 ∧ Reading L K [] xs := by
  have cut : ¬ Through L (linePoint R 0) horizontal := by
    rintro ⟨_,lt,⟨s,_,_,_,neg,_,_,left,_⟩,_⟩
    have low := (a.inside _ lt _ left).2.2
    rw [display_origin] at low
    simp only [O,move,horizontal] at low;grind
  obtain ⟨xs,len,data⟩ := read_tail a 0 (by decide) cut
  exact ⟨xs,by omega,by rw [show wide []=0 by rfl,Semiring.natCast_zero];exact a,
    fun l m r e => by simpa using data l m r e⟩

end Forced
