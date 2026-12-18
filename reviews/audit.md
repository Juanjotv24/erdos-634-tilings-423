# Audit appendix

The second reviewer was Claude, an AI system. The record distinguishes earlier investigations from the review of the clean draft 4 archive. The mathematical text and the packaged software still need expert review.

| Level of independence | Scope |
|---|---|
| Separate implementations | Exact constructions for f from 2 to 6, apex replacements, strips, Delta 32 and T8, the 381-tile crop and six right-leg patches. Separate class filters, CP-SAT tiling and rigidity counts. Local tests on 82 actual T4 tilings. |
| Read and rerun | Five-class RUP checker with 100 adversarial changes, incidence rules for crossing words and start 44, and the proof for set 12 at 77. No independent implementation of these checkers was supplied. |
| Mathematical inspection | Passage at 60, exchange of 61a and 61c in a crossing, integer reduction for chords, and the obstruction code. |


A test on 60 related T4 tilings never met the barrier hypothesis. It provides no test of that implication. The sampled constructions share a common structure. Removing a redundant literal can leave a valid proof.

## Review of draft 4 on 18 December 2026

Claude checked all 363 entries of the source manifest. Including the manifest itself gives 364 files. The review ZIP also contained the compiled PDF. The nine Python groups and secondary RUP replay completed in 217 seconds. A separate run took 123 seconds. All 15 Lean statements compiled under the standard axiom set, ten in Lake and five separately in that version. The 58-page PDF compiled without warnings. The reviewer reported no personal paths or private PDF metadata.

The mathematical reading covered §6, including the inventory and the 13 and 29 placements, Theorem 4.5, and the twelve-candidate incidence model. The reviewer found no gap in those arguments. A separate implementation tested both directions of the boundary rays at the relevant vertices of the four strip witnesses. They have 12032, 13583, 15228 and 16967 tiles. No violation of L01, L02, L03 or B12 was observed. The prefix of T19 agrees with the start of origin 61 through the first four long block edges. The crop obstruction still depends on the specified placements.

The review did not reimplement either the RUP checker or the incidence checker, validate every initial clause separately, or cover §§7–10 or Appendix F in detail. It does not certify draft 5. The [strip controls](../code/results/constructions/sector_controls.py) are a new implementation of the comparison in this distribution. The external reviewer's temporary script is not included.

## Suggested review order

1. Start with Lemma 6.1 and Proposition 6.2. B01 is a geometric proof. B03 invokes the thirteen B02 exclusions to obtain the block. D04 does not use this reduction. Confirm the [corrections](corrections.md) and follow L03 from B12. Verify the extra assumptions used by the later-corner files and the left-face conclusion L07.
2. Check both orientations of each class orbit after selecting the block. D08 and D09 have different conclusions. Inspect the 45-word input to the trace for 50 at 73.
3. Review the initial geometric clauses separately from propositional replay. The second replay still trusts the supplied clause support and lemma sequence as inputs to be tested.
4. Distinguish the 32 examples at 44 from an exhaustive enumeration of all fillings. Compare the Lean theorem signatures with the stated arithmetic premises.
