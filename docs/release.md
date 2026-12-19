# Review draft 7 · The eight-offset theorem in Lean

J.J.Tébar · 19 December 2026 · [v0.7.0-review](https://github.com/Juanjotv24/erdos-634-tilings-423/releases/tag/v0.7.0-review)

A dissection of the (141,192,192) triangle into congruent (4,15,16) triangles would admit a reading of the base with a 16-tile triangular grid starting at one of **16, 31, 46, 61, 65, 69, 73, 77**. The choice of end and grid is existential. **The existence of a dissection remains open.**

## Changes since draft 6

* Lean derives the base selection, opposite bank and inventory from a dissection, with reflections and T-junctions allowed.
* The geometric proofs justify the initial clauses, including boundary cuts, overlap and signed incidence. Kernel reduction checks the 13 trapezoid exclusions and 21 grid exclusions.
* `Trace423.eight_offsets` gives the eight alternatives. `Trace423.eight_selected` retains the local data in the same chart. Neither statement assumes external exclusions.
* The release retains the rigidity proof through k = f. The branch-specific fixed placements and the remaining questions at origin 61 have separate evidence. Expert review of the definitions and proof is welcome.

## Verification

The attached preprint describes the result in Section 6 and Appendix G. For an isolated check of the block theorem, extract `Block06.zip`, enter the Block06 directory and run `python -I -S run_all.py` with the pinned Lean toolchain. The attached audit log records 185 modules and 217 axiom reports. The numbering of this standalone package is independent of the draft version.

The tagged repository also contains the integrated code, the original certificates and the full reproduction guide in `docs/verification.md`. The top-level SHA256.txt covers the distributed source files other than itself. No DOI has been assigned by this release.
