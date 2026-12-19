# Rigidity 05 | The boundary proof and rigidity through k = f

J.J.Tébar · Lean proof for Section 4

## Result and scope

For coprime integers 0 < e < f, put a = ef, b = f² − e² and c = f².
For every integer 1 ≤ k ≤ f, a dissection of the similar triangle
Δ_k by congruent copies of the triangle with sides a, b and c has
exactly the ordinary grid regions. The endpoint k = f is included.

Read [RealRigidity.lean](RealRigidity.lean) first.

* `Rows.boundary_real` derives both `Caps.start` and `Caps.peel`.
* `Rows.rigidity_real` takes the parameter conditions, a dissection
  and k ≤ f. No auxiliary boundary, direction, row, angle, metric or
  normalization assumption remains.
* `Rows.rigidity_cartesian` spells out the measurement, containment,
  coverage and packing data using a given Cartesian basis for the chart.
* `Seam.grid_dissection` and `Seam.gridList_length` in GridExistence.lean
  prove existence of the standard dissection for every positive k and
  the length k² of its explicit list. `Seam.fixed_endpoint` checks
  existence and rigidity together for the (4,15,16) tile at k = 4.

This is a statement about similar triangles. The 423-tile isosceles
target is a different triangle. This result does not decide that
instance or Erdős Problem #634. No claim of priority or external
mathematical review is made.

## Formal model to review

The oblique coordinates use basis vectors of lengths b and c whose
difference has length a. The domain is x ≥ 0, y ≥ 0, x+y ≤ k.
TileShape.lean encodes a triangle by affine half-planes and opposite
vertices with prescribed squared distances. Reflections are allowed.
MetricFree.lean defines Dissection using a finite list, containment,
coverage of every point and disjoint interiors of distinct tiles.
No restriction to edge-to-edge tilings is used. PlaneBridge.lean relates
the metric to Cartesian measurements in this chart. An arbitrary external
tiling format must first be represented in these coordinates.

GeometricGrid.lean asserts both directions of equality of collections
of regions. Same compares the closed and strict regions. Repeated copies
of the very same list entry are immaterial. The theorem does not claim
that every input list, including repetitions, has length k². The
normalization is classical. It transports the proof back to the original
list. The model and its relation to the informal statement still merit
human review even when the kernel checks succeed.

## How the boundary argument works

1. **Exposed strips.** BoundaryWalk.lean builds a sequence of complete
   sides from the left wall to the opposite boundary. At height zero,
   a tile interior cannot cross out of the triangle. At later heights
   the inverse tiles underneath provide support. After a strip is
   removed the new width in b-units is strictly below f. Short.b forces
   every upper edge to have length b. This proves peel in Peel.lean
   and already suffices for the first row when k < f.
2. **The long side.** Transpose.lean exchanges the axes. NormalRay.lean
   and Longest.lean prove that the physical side of length kc contains
   a c-edge. Otherwise each side segment has an obtuse end. An inward
   normal ray there enters the tile. Consecutive obtuse ends would
   overlap, while the two extreme endpoints forbid the corresponding
   rays. Once a c-edge is present, removing its length leaves (k−1)c.
   Short.c excludes b from the remaining word. This rules out the
   swapped initial placement in BoundaryEnds.lean.
3. **The initial corner.** FanContact through FanChoice examine a ray
   of slope z from the origin. Coverage yields the next incident
   triangle. The determinant and dot product identities come from its
   side lengths. An alpha corner gives the required horizontal b-edge
   or the forbidden swapped placement. An obtuse corner does not fit.
4. **No chain of beta corners can fill the corner.** In FanIntegers
   and FanTermination put z = y/x with x > 0, initially (x,y) = (1,0).
   For the next ray use Y = b²x + c²y and X = a²x − Y. Geometry gives
   X ≥ 0 and the next direction is proportional to (X,Y). Since f
   divides a and c and is coprime to b, X is nonzero modulo f whenever
   x is. Thus X > 0 and a next slope exists. After i steps, ix ≤ a²y.
   At i = a²+1 this contradicts Y ≤ a²x. This proves that the initial
   b-edge exists, without assuming the sector contains a single corner.
5. The remaining bottom length is (k−1)b, so the bottom is pure even
   at k = f. The old Corner interface stores arithmetical side data.
   After the actual horizontal word has been proved pure, corner_pure
   supplies a numerical witness of c labels. This witness is not a
   claim that the actual vertical word consists solely of c-edges.
6. Rigidity.lean joins the boundary proof to the earlier interior
   descent, forced orientations and exhaustion. GridExistence.lean
   independently checks the standard list, including coverage at
   boundary points via finite recurrence and affine limits.


[Build and audit instructions](../../../docs/verification.md#lean)
