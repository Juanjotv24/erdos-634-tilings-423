# The forced block in Section 6

See [Block423.lean](Block423.lean) and the [build instructions](../../../docs/verification.md#lean).

## Results and dependencies

All three theorems use the local data `Scene`, `Selected` and `Block.Base`
described below. The conclusions concern literal tile membership.

| Lean declaration | Conclusion | Additional inputs |
| --- | --- | --- |
| `inventory423` | Exactly three base edges of length 15, run length 4 or 5, and either H(4) or the width-5 height-1 trapezoid with exchange at (0,1) and run length 5 | None |
| `forcedH4` | All ten direct and six inverse placements of H(4) | Trapezoid exclusion at the chosen origin if it is in the list of 13 |
| `eightOrigins` | H(4) and origin in {16,31,46,61,65,69,73,77} | Previous exclusion and grid exclusion if the origin is in the list of 21 |

The lists and arithmetic are checked in Lean. The exclusion inputs are explicit
implications, not Lean replays of the external incidence or RUP certificates.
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

## Remaining formalization

Derive the local assumptions simultaneously from an arbitrary tiling of the
actual target. In particular, connect the separate word-selection lemma
`Selection.selected` to the boundary geometry, derive the opposite bank
from coverage rather than taking its side intervals as input, and transport
the oriented coordinates and the inventory. Then connect the external
exclusions to these precise predicates. A useful next step is a boundary
walk on the left side of x=0, with tangential coordinate 15y and inward
direction toward negative x. The existing `EdgeWalk` and `FullSide` proofs
provide the pattern. No new origin is eliminated by this checkpoint.
