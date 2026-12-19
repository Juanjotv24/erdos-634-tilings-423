# On tiling the (141,192,192) triangle with 423 copies of the (4,15,16) triangle: partial results related to Erdős Problem #634

**J.J.Tébar** · [Download the preprint (PDF)](https://github.com/Juanjotv24/erdos-634-tilings-423/releases/download/v0.7.0-review/Erdos_634_Tebar_Review_07.pdf) · [Release and source archive](https://github.com/Juanjotv24/erdos-634-tilings-423/releases/tag/v0.7.0-review)

**Review draft 7 · 19 December 2026 · The tiling question remains open.** Read the [LaTeX draft](report/main.tex), [claim register](docs/claims.csv) and [corrections](reviews/corrections.md). Expert review is welcome.

**New in draft 7.** Lean now proves that every such dissection admits a reading of the base with a 16-tile grid starting at one of **16, 31, 46, 61, 65, 69, 73, 77**. The [formal theorem](code/lean/geometry/EightOffsets.lean) starts from the dissection and checks both families of exclusions. All eight candidates remain open. The [grid rigidity theorem](code/lean/geometry/RealRigidity.lean) is also formalized.

[Proof map](code/lean/geometry/block.md) · [Verification guide](docs/verification.md#lean) · [Standalone Lean package](https://github.com/Juanjotv24/erdos-634-tilings-423/releases/download/v0.7.0-review/Block06.zip)

## Two questions

When must a triangle tiled by smaller copies of itself have the ordinary grid? For coprime integers $0<e<f$, take the tile with sides $ef,f^2-e^2,f^2$. The ordinary grid divides each side into $k$ equal parts and draws parallels to the sides. It is unique at each integer scale $1\le k\le f$. A rhombus replacement gives a different tiling at every $k\ge e+f$. In the gap, we prove uniqueness under a half-turn pairing hypothesis.

The second question concerns a different target. Can the isosceles triangle $T_3(1,4)$ with sides $141,192,192$ be tiled by congruent triangles of sides $4,15,16$? The area ratio is $47\cdot3^2=423$. Reflections and T-junctions are allowed. A tiling would establish that 423 is attainable. Excluding this pair alone would leave other possible shapes to address. [Erdős Problem #634](https://www.erdosproblems.com/634) asks which counts are attainable across all triangles.

## Results and limits

| Topic | Status | What follows |
|---|---|---|
| Similar enlargements | PROVED · CONSTRUCTION | Lean checks grid uniqueness through $k=f$. The two bounds meet for $e=1$. |
| Half-turn pairing | CONDITIONAL | Below $e+f$, a different tiling must violate pairing along an interior edge of length $f^2-e^2$. |
| Local geometry | CERTIFIED · CONSTRUCTION | Four regular apex steps are sharp. Strips show that a fifth tile starting at the small angle need not force four base edges of length 15. |
| Boundary reduction | PROVED · CERTIFIED | Lean derives the base inventory and checks 13 trapezoid and 21 grid exclusions. A selected block has one of eight offsets. |
| Orientation classes | CERTIFIED · CONDITIONAL | At least six classes are required. The reductions exclude 50 of 57 six-class sets up to reflection. |
| Origin 61 | PROVED · CONDITIONAL · OPEN | The two endings are equivalent for crossings. For endpoints we have a one-way reduction. Checked traces leave 103 crossing and 200 endpoint sequences. |
| Crossing start 44 | CERTIFIED · CONSTRUCTION | Seven more tiles are forced. Each of 32 gap assignments has a local example that fails to extend. Other fillings may exist. |

**PROVED** denotes a written proof awaiting expert review. **CERTIFIED** denotes a finite check under stated inputs. **CONSTRUCTION** gives a verified example. **CONDITIONAL** flags an additional assumption or reduction. **OPEN** marks an unresolved question. **NEGATIVE** records an incomplete search. The register gives one status per claim and lists its dependencies.

## Read and reproduce

Use CPython 3.12 without optimization. The default run is offline and uses only the standard library.

~~~sh
python -I -S run_all.py --export
pdflatex -halt-on-error report/main.tex
pdflatex -halt-on-error report/main.tex
~~~

The first command verifies nine groups, then rebuilds unit propagation in 184 proofs. In two draft 4 runs the Python checks took 123 and 217 seconds. Runtime depends on hardware and system load. Omit `--export` to skip the derived tables. See [verification](docs/verification.md) for individual commands, optional OR-Tools, Lean and catalogue regeneration.

* [Report](report/main.tex) includes [local geometry](report/sections/05-local.tex), [orientation classes](report/sections/07-classes.tex), computational methods and seven appendices.
* [Claim register](docs/claims.csv) lists 85 results, limits and questions in dependency order. [Proof inventory](docs/manifest.csv) maps replay groups to files.
* `code/results/` contains the individual runners. `certificates/` holds compressed proof inputs. The constructions are rebuilt from integer templates.
* [Rigidity](code/lean/geometry/rigidity.md), [block growth](code/lean/geometry/block.md) and [arithmetic](lean/README.md) describe the formal proofs. See the [audit](reviews/audit.md) and [release checklist](docs/release.md).

The compiled preprint is attached to the GitHub prerelease. The source archive includes the code, Lean files and proof inputs. After building the [Lean project](lean/README.md), run both audits from the repository root with the pinned toolchain. The [verification guide](docs/verification.md#lean) also gives the Lean-core-only command.

~~~sh
python -I -S code/lean/audit.py
python -I -S code/lean/geometry/run_all.py --project lean
~~~

## Reviewing the work

Please review how [Dissection423 and AtOffset](code/lean/geometry/FromTiling.lean) encode the target and the directed base, and how the geometric model supplies the [incidence rules](code/lean/geometry/TrapezoidBlock.lean). The five-class exclusion D04 can be checked independently of this reduction. For corrections, please open an issue identifying the claim, page or proof file and the specific step in question.

## Citation and reuse

Cite J.J.Tébar, the title, review draft 7 (v0.7.0-review), 19 December 2026 and the claim IDs used. See [CITATION.cff](CITATION.cff). The [license](LICENSE) covers original code under MIT and original text, figures, data and certificates under CC BY 4.0.
