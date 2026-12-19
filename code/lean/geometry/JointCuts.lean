import JointMoves

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

variable {z b u : R}

/- Exact slope elimination, descending in the incoming slope.
   Every row checks all three rotations, including the ones that
   would skip over the endpoint. No numerical tolerances. -/
private theorem ray_164348393759 (pr : Progress L u) (bad : Forbidden u)
    (hi : z ≤ u) (sup : Support (fan L) (O R) (ray z)) (eq : 164348393759*z=201126696975) : False := by
  have lt : z < u := by unfold Forbidden at bad;grind
  obtain ⟨t,gt,le,bk,opt⟩ := pr z lt sup
  have cross : 164348393759*(z*t)=201126696975*t := by grind
  unfold MoveTo at opt
  have cap : 7936*t ≤ 10575 := by unfold Forbidden at bad;grind
  grind

private theorem ray_2639 (pr : Progress L u) (bad : Forbidden u)
    (hi : z ≤ u) (sup : Support (fan L) (O R) (ray z)) (eq : 2639*z=3135) : False := by
  have lt : z < u := by unfold Forbidden at bad;grind
  obtain ⟨t,gt,le,bk,opt⟩ := pr z lt sup
  have cross : 2639*(z*t)=3135*t := by grind
  unfold MoveTo at opt
  have cap : 7936*t ≤ 10575 := by unfold Forbidden at bad;grind
  grind

private theorem ray_893896431 (pr : Progress L u) (bad : Forbidden u)
    (hi : z ≤ u) (sup : Support (fan L) (O R) (ray z)) (eq : 893896431*z=981693151) : False := by
  have lt : z < u := by unfold Forbidden at bad;grind
  obtain ⟨t,gt,le,bk,opt⟩ := pr z lt sup
  have cross : 893896431*(z*t)=981693151*t := by grind
  unfold MoveTo at opt
  have cap : 7936*t ≤ 10575 := by unfold Forbidden at bad;grind
  have cases' : 164348393759*t=201126696975 := by grind
  exact ray_164348393759 pr bad le bk cases'

private theorem ray_209 (pr : Progress L u) (bad : Forbidden u)
    (hi : z ≤ u) (sup : Support (fan L) (O R) (ray z)) (eq : 209*z=225) : False := by
  have lt : z < u := by unfold Forbidden at bad;grind
  obtain ⟨t,gt,le,bk,opt⟩ := pr z lt sup
  have cross : 209*(z*t)=225*t := by grind
  unfold MoveTo at opt
  have cap : 7936*t ≤ 10575 := by unfold Forbidden at bad;grind
  have cases' : 2639*t=3135 := by grind
  exact ray_2639 pr bad le bk cases'

private theorem ray_981693151 (pr : Progress L u) (bad : Forbidden u)
    (hi : z ≤ u) (sup : Support (fan L) (O R) (ray z)) (eq : 981693151*z=997502415) : False := by
  have lt : z < u := by unfold Forbidden at bad;grind
  obtain ⟨t,gt,le,bk,opt⟩ := pr z lt sup
  have cross : 981693151*(z*t)=997502415*t := by grind
  unfold MoveTo at opt
  have cap : 7936*t ≤ 10575 := by unfold Forbidden at bad;grind
  have cases' : 893896431*t=981693151 := by grind
  exact ray_893896431 pr bad le bk cases'

private theorem ray_1 (pr : Progress L u) (bad : Forbidden u)
    (hi : z ≤ u) (sup : Support (fan L) (O R) (ray z)) (eq : 1*z=1) : False := by
  have lt : z < u := by unfold Forbidden at bad;grind
  obtain ⟨t,gt,le,bk,opt⟩ := pr z lt sup
  have cross : 1*(z*t)=1*t := by grind
  unfold MoveTo at opt
  have cap : 7936*t ≤ 10575 := by unfold Forbidden at bad;grind
  have cases' : 209*t=225 := by grind
  exact ray_209 pr bad le bk cases'

private theorem ray_66500161 (pr : Progress L u) (bad : Forbidden u)
    (hi : z ≤ u) (sup : Support (fan L) (O R) (ray z)) (eq : 66500161*z=63270225) : False := by
  have lt : z < u := by unfold Forbidden at bad;grind
  obtain ⟨t,gt,le,bk,opt⟩ := pr z lt sup
  have cross : 66500161*(z*t)=63270225*t := by grind
  unfold MoveTo at opt
  have cap : 7936*t ≤ 10575 := by unfold Forbidden at bad;grind
  have cases' : 981693151*t=997502415 := by grind
  exact ray_981693151 pr bad le bk cases'

private theorem ray_16 (pr : Progress L u) (bad : Forbidden u)
    (hi : z ≤ u) (sup : Support (fan L) (O R) (ray z)) (eq : 16*z=15) : False := by
  have lt : z < u := by unfold Forbidden at bad;grind
  obtain ⟨t,gt,le,bk,opt⟩ := pr z lt sup
  have cross : 16*(z*t)=15*t := by grind
  unfold MoveTo at opt
  have cap : 7936*t ≤ 10575 := by unfold Forbidden at bad;grind
  have cases' : 1*t=1 := by grind
  exact ray_1 pr bad le bk cases'

private theorem ray_281201 (pr : Progress L u) (bad : Forbidden u)
    (hi : z ≤ u) (sup : Support (fan L) (O R) (ray z)) (eq : 281201*z=251009) : False := by
  have lt : z < u := by unfold Forbidden at bad;grind
  obtain ⟨t,gt,le,bk,opt⟩ := pr z lt sup
  have cross : 281201*(z*t)=251009*t := by grind
  unfold MoveTo at opt
  have cap : 7936*t ≤ 10575 := by unfold Forbidden at bad;grind
  have cases' : 66500161*t=63270225 := by grind
  exact ray_66500161 pr bad le bk cases'

private theorem ray_251009 (pr : Progress L u) (bad : Forbidden u)
    (hi : z ≤ u) (sup : Support (fan L) (O R) (ray z)) (eq : 251009*z=208785) : False := by
  have lt : z < u := by unfold Forbidden at bad;grind
  obtain ⟨t,gt,le,bk,opt⟩ := pr z lt sup
  have cross : 251009*(z*t)=208785*t := by grind
  unfold MoveTo at opt
  have cap : 7936*t ≤ 10575 := by unfold Forbidden at bad;grind
  have cases' : 281201*t=251009 ∨ 2639*t=3135 := by grind
  rcases cases' with h0|h1
  · exact ray_281201 pr bad le bk h0
  · exact ray_2639 pr bad le bk h1

private theorem ray_13919 (pr : Progress L u) (bad : Forbidden u)
    (hi : z ≤ u) (sup : Support (fan L) (O R) (ray z)) (eq : 13919*z=10575) : False := by
  have lt : z < u := by unfold Forbidden at bad;grind
  obtain ⟨t,gt,le,bk,opt⟩ := pr z lt sup
  have cross : 13919*(z*t)=10575*t := by grind
  unfold MoveTo at opt
  have cap : 7936*t ≤ 10575 := by unfold Forbidden at bad;grind
  have cases' : 251009*t=208785 ∨ 209*t=225 := by grind
  rcases cases' with h0|h1
  · exact ray_251009 pr bad le bk h0
  · exact ray_209 pr bad le bk h1

private theorem ray_47 (pr : Progress L u) (bad : Forbidden u)
    (hi : z ≤ u) (sup : Support (fan L) (O R) (ray z)) (eq : 47*z=31) : False := by
  have lt : z < u := by unfold Forbidden at bad;grind
  obtain ⟨t,gt,le,bk,opt⟩ := pr z lt sup
  have cross : 47*(z*t)=31*t := by grind
  unfold MoveTo at opt
  have cap : 7936*t ≤ 10575 := by unfold Forbidden at bad;grind
  have cases' : 13919*t=10575 ∨ 1*t=1 ∨ 2639*t=3135 := by grind
  rcases cases' with h0|h1|h2
  · exact ray_13919 pr bad le bk h0
  · exact ray_1 pr bad le bk h1
  · exact ray_2639 pr bad le bk h2

theorem ray_31 (pr : Progress L u) (bad : Forbidden u)
    (hi : z ≤ u) (sup : Support (fan L) (O R) (ray z)) (eq : 31*z=15) : False := by
  have lt : z < u := by unfold Forbidden at bad;grind
  obtain ⟨t,gt,le,bk,opt⟩ := pr z lt sup
  have cross : 31*(z*t)=15*t := by grind
  unfold MoveTo at opt
  have cap : 7936*t ≤ 10575 := by unfold Forbidden at bad;grind
  have cases' : 47*t=31 ∨ 16*t=15 ∨ 209*t=225 := by grind
  rcases cases' with h0|h1|h2
  · exact ray_47 pr bad le bk h0
  · exact ray_16 pr bad le bk h1
  · exact ray_209 pr bad le bk h2

theorem fence_forces (a : Tiled L U K) (pu : 0 < U) (pk : 0 < K)
    (cut : Fence L u) (bad : Forbidden u) : NoFifteen L := by
  intro b
  obtain ⟨_,_,_,_,_,d⟩ := first_blade a b
  obtain ⟨t,_,le,bk,_,first⟩ := d.follow a cut (by unfold Forbidden at bad;grind)
  have pr := progress a pu pk cut
  rcases first rfl rfl with eq|eq
  · exact ray_31 pr bad le bk eq
  · exact ray_1 pr bad le bk (by grind)

end Forced
