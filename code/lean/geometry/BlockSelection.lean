import SelectedRun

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

/-- Every base cut has two charts, both in the specified family P.
    The input is the full boundary, without any preferred run. -/
structure BoundaryData (P : List (Tile R) → Prop) (xs : List Letter) : Prop where
  size : wide xs=141
  charts : ∀ l r, xs=l++r → ∃ j : Joint R (mirror l) r, P j.fwd ∧ P j.bwd

variable {P : List (Tile R) → Prop}

theorem BoundaryData.atlas (data : BoundaryData P xs) : Atlas R xs := by
  refine ⟨data.size,?_⟩
  intro l r e;obtain ⟨j,_⟩ := data.charts l r e;exact ⟨j⟩

theorem numB_mirror (xs : List Letter) : numB (mirror xs)=numB xs := by
  have := wide_mirror xs
  unfold wide at this
  rw [units_mirror] at this;omega

theorem count_long (bs : List Bool) (xs : List Letter) :
    numB (bs.map big ++ xs)=numB xs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,List.cons_append]
    simpa [numB,shortB] using ih

/-- Selection and both inventory counts belong to the same chart. -/
theorem derive_selection (data : BoundaryData P xs) :
    ∃ L K n p q h t, P L ∧ Tiled L ((4*p+15*q:Nat):R) K ∧ NoFifteen L ∧ Scene L K ∧ Selected L n K ∧ Block.Base n p q h t ∧
      numB xs=q+t := by
  obtain ⟨p,q,L,K,e,chosenP,chosen⟩ := select_cut data.size P data.charts
  obtain ⟨d,no,bs,r,eq,st⟩ := chosen
  subst q
  obtain ⟨ok,tail,len⟩ := oriented_ends data.atlas e (v₀:=true::bs) (r₀:=r) rfl
  have ne : p ≠ [] := by intro z;subst p;exact d.atStart
  have pos := cast_less (R:=R) (wide_pos p ne)
  rw [Semiring.natCast_zero] at pos
  let v := true::bs
  have rd : Reading L K p (v.map big ++ r) := d
  change wide p + wide (v.map big ++ r) = 141 at len
  refine ⟨L,K,v.length,units p,numB p,units r,numB r,chosenP,d.tiles,no,d.tiles.scene pos,
    ⟨d.alpha,fun i lt => rd.longs lt,rd.far st len,left_bank d.tiles pos no⟩,
    ⟨by simp [v],ok.resolve_left ne,?_,?_⟩,?_⟩
  · intro z
    rcases tail with a|m
    · rw [a];rfl
    omega
  · rw [wide_append,long_span] at len;unfold wide at len;omega
  have app (a b : List Letter) : numB (a++b)=numB a+numB b := by
    simp [numB]
  change xs=mirror p++(v.map big++r) ∨ xs=mirror (v.map big++r)++p at e
  rcases e with e|e <;> rw [e,app,numB_mirror,count_long] <;> omega

/-- B04 and the local geometric alternative. No exclusion inputs. -/
theorem inventory_from_boundary (data : BoundaryData P xs) :
    numB xs=3 ∧ ∃ L, P L ∧ (GridH L 4 ∨ Trap L 5 1 0) := by
  obtain ⟨L,_,_,_,_,_,_,owner,_,_,h,sel,base,total⟩ := derive_selection data
  obtain ⟨cnt,_,_,alt⟩ := inventory423 h sel base
  exact ⟨total.trans cnt,L,owner,alt.imp_right And.right⟩

/-- The selected chart, the two inventory counts and the directed
    origin are kept together for the external exclusion inputs. -/
def Rejects (P : List (Tile R) → Prop) (origins : List Nat) (test : List (Tile R) → Prop) :=
  ∀ L K n p q h t, P L → Tiled L ((4*p+15*q:Nat):R) K → NoFifteen L → Scene L K → Selected L n K → Block.Base n p q h t →
    4*p+15*q ∈ origins → ¬ test L

theorem block_from_boundary (data : BoundaryData P xs)
    (ex : Rejects P Block.trapezoids (fun L => Trap L 5 1 0)) :
    ∃ L, P L ∧ GridH L 4 := by
  obtain ⟨L,K,n,p,q,h,t,owner,til,no,scene,sel,base,_⟩ := derive_selection data
  exact ⟨L,owner,forcedH4 scene sel base (ex L K n p q h t owner til no scene sel base)⟩

theorem origins_from_boundary (data : BoundaryData P xs)
    (ex : Rejects P Block.trapezoids (fun L => Trap L 5 1 0))
    (eg : Rejects P Block.rejected (fun L => GridH L 4)) :
    ∃ L K n p q h t, P L ∧ Tiled L ((4*p+15*q:Nat):R) K ∧ NoFifteen L ∧ Scene L K ∧ Selected L n K ∧ Block.Base n p q h t ∧
      numB xs=3 ∧ GridH L 4 ∧ 4*p+15*q ∈ [16,31,46,61,65,69,73,77] := by
  obtain ⟨L,K,n,p,q,h,t,owner,til,no,scene,sel,base,total⟩ := derive_selection data
  have cnt := (inventory423 scene sel base).1
  exact ⟨L,K,n,p,q,h,t,owner,til,no,scene,sel,base,total.trans cnt,
    eightOrigins scene sel base (ex L K n p q h t owner til no scene sel base)
      (eg L K n p q h t owner til no scene sel base)⟩

end Forced
