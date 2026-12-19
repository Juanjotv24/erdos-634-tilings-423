# The forced block in Section 6

[EightOffsets.lean](EightOffsets.lean) proves `Trace423.eight_offsets` and `Trace423.eight_selected` from `Forced.Dissection423`. The latter keeps the selected run, the base inventory and the opposite-bank restriction in the same chart. See the [build instructions](../../../docs/verification.md#lean).

The choice of starting point and base direction is existential. The theorem leaves the eight origins open and does not constrain every other grid in the same dissection.

## Intermediate lemmas in Block423.lean

All three theorems use the local data `Scene`, `Selected` and `Block.Base`
described below. The conclusions concern literal tile membership.

| Lean declaration | Conclusion | Additional inputs |
| --- | --- | --- |
| `inventory423` | Exactly three base edges of length 15, run length 4 or 5, and either H(4) or the width-5 height-1 trapezoid with exchange at (0,1) and run length 5 | None |
| `forcedH4` | All ten direct and six inverse placements of H(4) | Trapezoid exclusion at the chosen origin if it is in the list of 13 |
| `eightOrigins` | H(4) and origin in {16,31,46,61,65,69,73,77} | Previous exclusion and grid exclusion if the origin is in the list of 21 |

The proofs below supply all these inputs from a dissection.
The growth proof needs no restriction on edge directions. It does not assert
that every possible word returned by an auxiliary partition is realized.

## Coordinates and assumptions

Take U as origin, oriented toward the stop. In the basis E,F of the report the
squared norm is 256 x² + 465 xy + 225 y². A horizontal unit has length 16, a
vertical one 15 and the diagonal (-1,1) has length 4. The local library orders
the lengths as (4,16,15). `renameEdge` converts back to (4,15,16).
`Patch L s r` requires direct tiles at i+j<s and inverse tiles at i+j+1<s,
with nonnegative i,j and j<r. `GridH L w` is the case s=r=w.

* `Scene L K` assumes a finite packing of shaped triangles in canonical
  half-plane representation, inside y≥0 and x+y≤K, covering the whole wedge
  x,y≥0, x+y≤K. Tiles to the left of the vertical seam are allowed.
  The intended K is (141−U)/16 in physical base units, where U here denotes
  the distance to the chosen origin. Canonical representation fixes the
  encoding of a tile with known grid vertices.
* `Selected L n K` supplies n whole horizontal unit sides, an initial alpha
  (opposite length 4), and either the right corner or a following obtuse
  corner (opposite length 16). For each already present H(w), 1≤w≤3 and
  w≤n, `LeftBank` supplies a word of sides covering the opposite vertical
  bank up to at least 15w and starting with 4 or 16. Each open interval is
  covered by a tile lying to the left. No crossing or diagonal is assumed.
* `Block.Base n P Q Ht B` records 4P+15Q+16n+4Ht+15B=141 with n,P positive
  and Ht=0 implying B=0. Outside the run a length-16 edge counts as four
  length-4 units. The origin is 4P+15Q.

## Proof map

1. `BlockGate`, `BlockDirection` and `BlockSSS` use packing, a short upward
   ray and squared distances to restrict the next tile to a direct placement
   or an exchange, and to force inverse placements on a diagonal.
2. `BlockScene` and `BlockDiagonal` use coverage and the existing seam
   lemmas. A crossing at the high endpoint prevents overrun. A diagonal of
   length 4r≤12 consists of r whole short sides. The inverse tiles follow
   by descending induction.
3. `BlockStep.extend` (declaration `Forced.extend`) visits the new vertices.
   The first failure of a direct placement supplies the next exchange.
   `BlockRoof` constructs the upper partition from the exchange itself.
4. `BlockBank.rules` (declaration `Forced.rules`) realizes both abstract
   transitions in `Growth.lean`. `BlockStop` proves the terminal obstruction
   by exhibiting a point of the next tile strictly inside a forbidden
   inverse tile. `Block423` derives the first direct tile and combines these
   facts with the finite inventory and origin checks.

## From an arbitrary dissection to eight offsets

1. [FromTiling](FromTiling.lean) defines the ordered-field dissection and derives both readings of the base. The selection, opposite bank and stop are obtained geometrically. The proof permits T-junctions and reflections.
2. [TrapezoidBlock](TrapezoidBlock.lean) derives the three local laws of the incidence checker. [LegCuts](LegCuts.lean) proves the boundary tests for a run of length 80. [Separation](Separation.lean) uses the finite planar Helly theorem to justify the strict overlap test. [EndpointBalance](EndpointBalance.lean) treats directed endpoints, including a tile straddling a joint. [ReplyRead](ReplyRead.lean) covers the six side assignments and the two signs.
3. [Thirteen](Thirteen.lean) combines the kernel checks on the 13 trapezoid traces. [LocatedBlock](LocatedBlock.lean) forces the ten direct and six inverse tiles at one of 29 offsets.
4. [FourCuts](FourCuts.lean) treats the length-64 run of the grid. [GridBridge](GridBridge.lean) derives the grid checker assumptions. [EightOffsets](EightOffsets.lean) combines 14 initial cases, four left-end and three right-end cases. [Counts by offset](grid_counts.csv) identify each trace. Trapezoid and grid exclusions can refer to the same offset because they exclude different local patterns.
5. [RUP423](RUP423.lean) proves the reverse unit propagation checker sound. [Clause423](Clause423.lean) and [GridClause](GridClause.lean) justify the initial clauses. The three audits [04](Audit04.lean), [05](Audit05.lean) and [06](Audit06.lean) examine 217 declarations. Audit06 includes two rejection tests per grid trace.

Further corner and branch restrictions, including the fixed-position counts in B08, are outside this theorem.
