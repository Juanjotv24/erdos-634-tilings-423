# Corrections and scope through review draft 3

## The range in Lemma 30

Page 22 of [Beeson and Roșu, v4](https://arxiv.org/pdf/2607.23453v4#page=22) prints $1\le n<k$. The proposed change to a strict lower bound would omit the first case. Section 4 retains the inclusive range and proves the assertions also at $j=1$.

## The small isosceles targets

[Lemma 35 and Theorem 37](https://arxiv.org/pdf/2607.23453v4#page=33) use $X=jk^3$ and $Y=jm(3k^2-m^2)$. At $(m,k)=(1,4)$ this gives $X=64j$ and $Y=47j$. Theorem 37 covers $T_1(1,4)$. [Beeson v6, Table 4](https://arxiv.org/pdf/1206.2229v6#page=75) credits Bonfioli at 188. O08 gives a separate geometric argument for these two targets.

## Crossing and normalization

A crossing at 60 yields a normalized $H(5)$ after a rhombus replacement. The reverse implication requires $t<60$ on the opposite bank. The endpoint $t=60$ is arithmetically possible. No full tiling realizing that endpoint has been exhibited here. See O03–O04.

The crossing equivalence preserves the ordered bank. For an endpoint the reduction from 61a to 61c uses the fourth-joint certificate. The reverse procedure has three possible exceptions. The table counts 35 placements common to the two endings. Imposing a second full corner grid unconditionally in 61a would overstate what is forced.

## Examples and exclusions

O10 records six local patches. O11 records the failure of those particular patches. O12 gives a direct check of the two possible senses of an incoming edge. These results leave the origin open. Likewise the counts reported in R11 describe finite direction bands, with exact comparisons of the solutions returned. The proofs of rigidity do not depend on the counts.

## Selection, certificates and the leg count

Section 6 proves that the alternatives in B01 exhaust the possibilities. The phrase about what the checker did not establish was ambiguous. Each alternative already uses at least four base edges of length 16, so B04 follows without any computation. B03 is classified as CERTIFIED because it combines that proof with the thirteen verified exclusions B02. The selection starts at an internal point of the base. Section 6 now names all five corners in the growth step.

No subsequent entry in the dependency register uses the count on a leg. It is now Proposition F.1 in Appendix F. In the proof for the two smaller targets, a boundary endpoint of the advancing bank would require the same impossible short partition.

## Verification scope

Draft 4 adds the local, construction, five-class, six-class and prior-check groups. B12 now identifies the six short-start traces separately from the seven block-dependent ones in B10. The register now includes L06 and L07. Exported tables are regenerated from the proof files. The checks concern the stated tile and target under the written reductions. The arithmetic has partial Lean coverage. The complete geometric and computational chain awaits expert human review and formalization.

## Draft 5 packaging

The Lean workflow keeps the standalone file outside Lake and checks all fifteen axiom reports together. The release tree contains a regular directory of Lean sources. The PDF build entry point is report/main.tex and the PDF is kept as a release attachment. The case study, labels and conclusions are unchanged. Timings are observations on individual machines.

## Draft 6 formalization

The old description of Lean as arithmetic only is superseded. R05 now has a proof over the reals in the specified chart. B01 and B04 have a formal growth and inventory argument after selection. B03 and B05 still need the external exclusions as inputs. D01 has a formal finite reduction given its nine covering conditions. See [Appendix G](../report/appendices/G-lean.tex). No earlier audit is attributed to the new Lean modules.


## Draft 7 formalization

The selection and certificate assumptions described in the draft 6 entry have now been discharged for the stated target. See [EightOffsets.lean](../code/lean/geometry/EightOffsets.lean). The eight origins are necessary alternatives for a selected block. No origin among these eight has been proved realizable or excluded here. Earlier audits do not cover the new Lean proofs.
