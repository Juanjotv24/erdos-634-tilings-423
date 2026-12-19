import TipRay

namespace Trace423
open Lean.Grind Rows Seam Forced
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {u : Nat} {a b : Tri}

variable {K U x y z t : R} {p q w : Point R} {T V : Tile R} {f g h : Face R}
variable {v n : Point R} {A B C : Tile R}
variable {d i j l : Pt} {k b₁ b₂ : Int} {r : Point R}

def UnitDir (v : Point R) := 256*v.1*v.1+225*v.2*v.2+465*v.1*v.2=1

def Triple (p q w : Point R) (k i j : Int) :=
  distance2 tileSize p q = (k:R)*k ∧ distance2 tileSize p w = (i:R)*i ∧
  distance2 tileSize q w = (j:R)*j

theorem lengths_layout (sz : Sizes tileSize p q w) :
    ∃ k i j : Int, (k,i,j) ∈ layouts ∧ 0 < (k:R) ∧ Triple p q w k i j := by
  obtain ⟨aa,bb,cc⟩ := values R
  simp only [Sizes,Pair,aa,bb,cc] at sz
  rcases sz with ⟨_,⟨_,_⟩|⟨_,_⟩⟩|⟨_,⟨_,_⟩|⟨_,_⟩⟩|⟨_,⟨_,_⟩|⟨_,_⟩⟩
  · exact ⟨4,16,15,by decide,by grind,by unfold Triple;grind⟩
  · exact ⟨4,15,16,by decide,by grind,by unfold Triple;grind⟩
  · exact ⟨16,15,4,by decide,by grind,by unfold Triple;grind⟩
  · exact ⟨16,4,15,by decide,by grind,by unfold Triple;grind⟩
  · exact ⟨15,4,16,by decide,by grind,by unfold Triple;grind⟩
  · exact ⟨15,16,4,by decide,by grind,by unfold Triple;grind⟩

theorem area_one (sz : Sizes tileSize p q w) (o : Positive p q w) :
    orientR p q w = 1 := by
  let a := diff q p
  let b := diff w p
  have x : distance2 tileSize (O R) a = distance2 tileSize p q := by
    rw [translated,translated];simp only [O,a,diff,sq];grind
  have y : distance2 tileSize (O R) b = distance2 tileSize p w := by
    rw [translated,translated];simp only [O,b,diff,sq];grind
  have z : distance2 tileSize a b = distance2 tileSize q w := by
    rw [translated,translated];simp only [a,b,diff,sq];grind
  have ss : Sizes tileSize (O R) a b := by simp only [Sizes,x,y,z];exact sz
  have e := sizes_gram ss
  rw [determinant_formula] at e
  have gp : 0 < gram (A R tileSize) (B R tileSize) (C R tileSize) := by
    obtain ⟨aa,bb,cc⟩ := values R
    rw [aa,bb,cc];unfold gram;grind
  have sq1 := zero_right gp (b:=sq (Seam.det a b)-1) (by grind)
  have d : Seam.det a b=orientR p q w := by simp only [Seam.det,a,b,diff,orientR];grind
  rw [d] at sq1
  exact sq_unique o (by grind) (by unfold sq at *;grind)

theorem projection (unit : UnitDir v) (pos : 0<t)
    (sz : Sizes tileSize p (move p v t) w) (o : Positive p (move p v t) w)
    (len : Triple p (move p v t) w k b₁ b₂) (kp : 0<(k:R)) :
    t=(k:R) ∧
    2*t*(w.1-p.1) = ((k:R)*k+(b₁:R)*b₁-(b₂:R)*b₂)*v.1 - 465*v.1 - 450*v.2 ∧
    2*t*(w.2-p.2) = ((k:R)*k+(b₁:R)*b₁-(b₂:R)*b₂)*v.2 + 512*v.1 + 465*v.2 := by
  have area := area_one sz o
  have base : distance2 tileSize p (move p v t)=t*t := by
    rw [translated];simp only [sq,move]
    have eq := congrArg (fun x => x*t*t) unit
    grind
  obtain ⟨l,m,h⟩ := len
  have eq : t=(k:R) := sq_unique pos (Std.le_of_lt kp) (by unfold sq;grind)
  refine ⟨eq,?_⟩
  let c := (k:R)*k+(b₁:R)*b₁-(b₂:R)*b₂
  have dot : c = 512*(v.1*t)*(w.1-p.1)+450*(v.2*t)*(w.2-p.2)+
      465*((v.1*t)*(w.2-p.2)+(v.2*t)*(w.1-p.1)) := by
    unfold c;rw [← l,← m,← h,translated,translated,translated];simp only [sq,move];grind
  change _ = c*v.1-465*v.1-450*v.2 ∧ _ = c*v.2+512*v.1+465*v.2
  have d1 := congrArg (fun x => x*v.1) dot
  have d2 := congrArg (fun x => x*v.2) dot
  have a1 := congrArg (fun x => x*(465*v.1+450*v.2)) area
  have a2 := congrArg (fun x => x*(512*v.1+465*v.2)) area
  have b1 := congrArg (fun x => 2*t*(w.1-p.1)*x) unit
  have b2 := congrArg (fun x => 2*t*(w.2-p.2)*x) unit
  simp only [orientR,move] at a1 a2
  grind

end Trace423
