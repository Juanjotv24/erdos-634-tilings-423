import LeftWalk
import FanAlgebra

namespace Forced
open Lean.Grind Rows Seam
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List (Tile R)} {T : Tile R} {p q w v : Point R} {f g h : Face R}
  {t K U : R} {i j r n s : Nat}

/-- For the fan at U use coordinates (y,-x). The lower half-plane
    has negative first coordinate, so every interior ray is (1,z). -/
def spin (p : Point R) : Point R := (p.1+shear R*p.2,p.2)
def unspin (p : Point R) : Point R := (p.1-shear R*p.2,p.2)
def pivot (l : Face R) : Face R := ⟨l.x,l.y-shear R*l.x,l.z⟩
def wheel (T : Tile R) := T.map pivot
def fan (L : List (Tile R)) := (sideList L).map wheel

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem sp_inv (p : Point R) : unspin (spin p) = p := by
  cases p;simp only [spin,unspin,Prod.mk.injEq];grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem back_fan (p : Point R) : undo (unspin p) = (-p.2,p.1) := by
  simp only [undo,unspin,Prod.mk.injEq];grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem pivot_val (l : Face R) (p : Point R) : val (pivot l) p = val l (unspin p) := by
  simp only [val,pivot,unspin];grind

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem spin_region (T : Tile R) (p : Point R) :
    (Closed (wheel T) p ↔ Closed T (unspin p)) ∧ (Inside (wheel T) p ↔ Inside T (unspin p)) := by
  simp only [Closed,Inside,wheel,List.forall_mem_map,pivot_val]
  exact ⟨True.intro,True.intro⟩

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem spin_mark (a : Marked T f g h p q w) :
    Marked (wheel T) (pivot f) (pivot g) (pivot h) (spin p) (spin q) (spin w) := by
  constructor
  · intro l;simp only [wheel,List.mem_map,a.faces];grind
  · simp only [pivot_val,sp_inv];exact a.first
  · simp only [pivot_val,sp_inv];exact a.second
  · simp only [pivot_val,sp_inv];exact a.third

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem fan_pack (pack : Packing L) : Packing (fan L) := by
  intro V hv W hw p b c
  obtain ⟨T,lt,rfl⟩ := List.mem_map.mp hv
  obtain ⟨Z,lz,rfl⟩ := List.mem_map.mp hw
  exact congrArg wheel (side_pack pack T lt Z lz (unspin p)
    ((spin_region T p).2.mp b) ((spin_region Z p).2.mp c))

theorem fan_solid (a : Tiled L U K) (lt : T ∈ fan L) : ∃ w, Inside T w := by
  obtain ⟨V,lv,rfl⟩ := List.mem_map.mp lt
  obtain ⟨u,ok⟩ := (side_shapes a.shape V lv).solid
  exact ⟨spin u,(spin_region _ _).2.mpr (by rw [sp_inv];exact ok)⟩

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem fan_fits (a : Tiled L U K) (lt : T ∈ fan L) (cl : Closed T p) : 0 ≤ p.1 := by
  obtain ⟨_,lv,rfl⟩ := List.mem_map.mp lt
  obtain ⟨V,hv,rfl⟩ := List.mem_map.mp lv
  have t := (side_region V _).1.mp ((spin_region _ _).1.mp cl)
  rw [back_fan] at t
  exact (a.inside _ hv _ t).1

theorem fan_regular (a : Tiled L U K) (z : R) : Regular (fan L) (ray z) := by
  intro V hv l hl flat
  obtain ⟨T,lt,rfl⟩ := List.mem_map.mp hv
  obtain ⟨f,lf,rfl⟩ := List.mem_map.mp hl
  have := (side_shapes a.shape T lt).normal f lf
  simp only [slope,ray,up,pivot] at flat ⊢
  intro bad
  have zero : f.x=0 := by grind
  rw [zero] at bad;grind

theorem fan_choose (a : Tiled L U K) (lt : T ∈ fan L)
    (lf : f ∈ T) (lg : g ∈ T) (ne : f ≠ g) :
    ∃ h w q p, Marked T f g h w q p ∧ Sizes fixed (unspin p) (unspin q) (unspin w) := by
  obtain ⟨V,hv,rfl⟩ := List.mem_map.mp lt
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp lf
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp lg
  obtain ⟨_,_,_,_,m,sz⟩ := choose_sizes (side_shapes a.shape V hv) hx hy
    (fun eq => ne (congrArg pivot eq))
  refine ⟨_,_,_,_,spin_mark m,?_⟩
  rw [sp_inv,sp_inv,sp_inv];exact sz

theorem fan_cover (a : Tiled L U K) (z : R) (pu : 0 < U ∨ U=0 ∧ 256*z<209) (pk : 0 < K) :
    Covered (fan L) (O R) (ray z) := by
  have d := affine_pos (z-1) pk
  have e : Soon fun t => 0 < 16*U + (209-256*z)*t := by
    rcases pu with pos|⟨eq,lt⟩
    · exact affine_pos _ (by grind)
    refine ⟨1,OrderedRing.zero_lt_one,fun t ht _ => ?_⟩
    have := OrderedRing.mul_pos (show 0 < 209-256*z by grind) ht;grind
  obtain ⟨b₀,h₀,g₀⟩ := d.both e
  refine ⟨b₀,h₀,fun s ps ss => ?_⟩
  have hs := g₀ s ps ss
  have h := affine_pos (-256) hs.2
  obtain ⟨b,hb,bound⟩ := h
  refine ⟨b,hb,fun t ht small => ?_⟩
  let p := move (move (O R) (ray z) s) up t
  have mem : Target U K (undo (unspin p)) := by
    have := bound t ht small
    rw [back_fan]
    simp only [p,Target,move,ray,O,up];grind
  obtain ⟨T,lt,cl⟩ := a.cover _ mem
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨T,lt,rfl⟩,rfl⟩,
    (spin_region _ _).1.mpr ((side_region _ _).1.mpr cl)⟩

end Forced
