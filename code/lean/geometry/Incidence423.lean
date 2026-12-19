import RUP423

namespace Trace423

/- Integer coordinates in the basis (1,z), with z=(1+i√63)/8.
   The target boundary is clockwise. All actual tiles are counterclockwise. -/

abbrev Pt := Int × Int
abbrev Tri := Pt × Pt × Pt
def D : Int := 4722366482869645213696
def outer : Tri := ((0,0),(48*D,180*D),(141*D,0))

def plus (a b : Pt) : Pt := (a.1+b.1,a.2+b.2)
def minus (a b : Pt) : Pt := (a.1-b.1,a.2-b.2)
def mul (k : Int) (a : Pt) : Pt := (k*a.1,k*a.2)
def divide (a : Pt) (k : Int) : Pt := (a.1/k,a.2/k)
def det (a b : Pt) := a.1*b.2-a.2*b.1
def norm (a : Pt) := 4*a.1*a.1+a.1*a.2+4*a.2*a.2

def cycle (a : Tri) : Tri := (a.2.1,a.2.2,a.1)
def same (a b : Tri) : Bool := a == b || a == cycle b || a == cycle (cycle b)
def verts (a : Tri) : List Pt := [a.1,a.2.1,a.2.2]
def pairs (a : Tri) : List (Pt × Pt) :=
  [(a.1,a.2.1),(a.2.1,a.2.2),(a.2.2,a.1)]

def crosses (a b : Tri) : Bool :=
  (pairs a).all fun (p,q) => (verts b).any fun r => decide (0 < det (minus q p) (minus r p))

def clash (a b : Tri) : Bool :=
  a != outer && b != outer && !same a b && crosses a b && crosses b a

/-- 4 and 15 generate every legal boundary length, since 16=4*4. -/
def legal (n : Int) : Bool := decide (15*((-n)%4) ≤ n)

def basePoint (u x : Int) : Bool :=
  let n := x/D
  x == D*n &&
    (if n ≤ u then legal n && legal (u-n)
     else if u+80 ≤ n then legal (n-u-80) && legal (141-n)
     else (n-u)%16 == 0)

def legPoint (y : Int) : Bool :=
  let n := (16*y)/(15*D)
  16*y == 15*D*n && legal n && legal (192-n)

def allowed (u : Nat) (p : Pt) : Bool :=
  let (x,y) := p
  let l := 180*x-48*y
  let r := 180*141*D-180*x-93*y
  decide (0 ≤ y ∧ 0 ≤ l ∧ 0 ≤ r) &&
    (y != 0 || basePoint u x) &&
    ((l != 0 && r != 0) || legPoint y)

def fits (u : Nat) (a : Tri) : Bool := (verts a).all (allowed u)

/-- Incidence at p of a directed side in unit direction v. The sign
    distinguishes the two ends of the side, not a compass direction. -/
structure Anchor where
  p : Pt
  v : Pt
  last : Bool
  len : Int

def touches (a : Tri) (w : Anchor) : Bool :=
  decide (0 < w.len) && norm w.v == 4*D*D &&
    (pairs a).any fun (p,q) =>
      (if w.last then q else p) == w.p && minus q p == mul w.len w.v

def cancelled (w : Anchor) : Bool :=
  (pairs outer).any fun (p,q) =>
    (if w.last then p else q) == w.p && det (minus q p) w.v == 0

/-- Third vertex from the oriented side and the three lengths.
    D is a common scale for the particular incidences in these traces. -/
def thirdNumer (k i j : Int) (d : Pt) : Pt :=
  plus (mul (k*k+i*i-j*j) d) (-15*d.1-120*d.2,120*d.1+15*d.2)

def candidate (p d : Pt) (atEnd : Bool) (k i j : Int) : Tri :=
  let a := if atEnd then minus p (mul k d) else p
  (a,plus a (mul k d),plus a (divide (thirdNumer k i j d) (2*k)))

def layouts : List (Int × Int × Int) :=
  [(4,15,16),(4,16,15),(15,4,16),(15,16,4),(16,4,15),(16,15,4)]

def integral (v : Pt) : Bool :=
  layouts.all fun (k,i,j) =>
    let t := thirdNumer k i j v
    mul (2*k) (divide t (2*k)) == t

def replies (w : Anchor) : List Tri :=
  layouts.flatMap fun (k,i,j) =>
    [candidate w.p w.v (!w.last) k i j,candidate w.p (mul (-1) w.v) (!w.last) k i j]

def active (a : Tri) (w : Anchor) : Bool := touches a w && !cancelled w && integral w.v

def grid (u : Nat) (i j : Int) : Pt :=
  (u*D+16*i*D+225*j*(D/16),15*j*(D/4))

def strip (u : Nat) : List Tri :=
  let x := grid u
  (([0,1,2,3,4] : List Int).map fun i => (x i 0,x (i+1) 0,x i 1)) ++
  (([0,1,2,3] : List Int).map fun i => (x (i+1) 0,x (i+1) 1,x i 1))

def swapped (u : Nat) : Tri :=
  let p := grid u 0 1
  (p,plus p (15*D,0),plus p (15*D,4*D))

def required (u : Nat) : List Tri :=
  [outer] ++ strip u ++ (if u=57 ∨ u=61 then [swapped u] else [])

def bank (u : Nat) : List Tri :=
  let p := grid u 0 0
  let d : Pt := (15*(D/16),D/4)
  [candidate p d false 4 15 16, candidate p d false 4 16 15,
    candidate p d false 16 4 15, candidate p d false 16 15 4]

/-- Geometric interface. The theorem about the traces quantifies over
    all predicates satisfying these conditions. -/
structure Model (u : Nat) (occ : Tri → Prop) : Prop where
  rotate : ∀ a b, a ≠ outer → same a b = true → occ a → occ b
  seed : ∀ a ∈ required u, occ a
  opposite : ∃ a ∈ bank u, occ a
  boundary : ∀ a, occ a → a ≠ outer → fits u a = true
  pack : ∀ a b, occ a → occ b → clash a b = false
  incidence : ∀ a w, occ a → active a w = true → ∃ b ∈ replies w, b ≠ outer ∧ occ b

end Trace423
