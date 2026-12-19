# Replaying review draft 7

Use CPython 3.12 from the repository root. The nine groups below use the standard library only. Run without optimization. The runner isolates imports, checks the local manifests and stops on failure. No compiler, SAT solver, downloaded evidence or saved search state is needed.

~~~sh
python -I -S run_all.py --export
~~~

Each group can also be run separately. An individual replay assumes the geometric inputs explained in the report. It does not recursively check earlier groups.

| Command after `python -I -S` | Inputs and scope |
|---|---|
| `code/results/apex-corners/run_all.py` | 100 sector proofs and 87 negative tests. The six short-start files needed by L03 are checked separately in forced-block. |
| `code/results/constructions/run_all.py` | Rebuilds the apex, family, rhombus and strip witnesses and the 381-tile crop. |
| `code/results/five-classes/run_all.py` | All minimum masks, four geometric contradictions, the signed tables and four negative tests. |
| `code/results/six-classes/run_all.py` | Connected enumeration, inventory and private directions, 14 global traces and 18 branch traces. Reads the apex module from apex-corners. |
| `code/results/prior-checks/run_all.py` | 44-tile control and restricted 284 catalogue and tree. The 24 historical filters are optional. |
| `code/results/forced-block/run_all.py` | 48 RUP files. Includes the 13 trapezoids, 21 grid exclusions, 7 corner choices, 6 local starts and fourth joint. |
| `code/results/origin-61/run_all.py` | Six witness files. Checks the placements, coverage, obstruction triples and determinant comparisons. The full-chord implication is a written proof. |
| `code/results/crossing-words/run_all.py --export` | Two enumerations, 16 tree files, 11 reusable rule files and rhombus substitutions. |
| `code/results/start-44/run_all.py --export` | One rule archive and one patch archive. Uses the word proved unique at 44 by the preceding group. |

All paths in a SHA-256 manifest are relative to its own directory. Each code manifest includes the shared modules used by its group. The tests deliberately corrupt in-memory copies of selected proofs. The original evidence is read only.

## Derived tables

The optional export recreates the following under `generated/`. Running the export again replaces these tables. Read masks as strings so that leading zeros survive.

| File under `crossing-words/` | Meaning |
|---|---|
| `tree-counts.csv` | Counts by ending and crossing start after trees alone |
| `tree-survivors.csv` | Intermediate words with both direct endpoint lists |
| `counts.csv` | Counts after both passes and endpoint normalization |
| `survivors.csv` | 103 crossings and 200 endpoints, with zero used as the endpoint marker |
| `blocked-rhombi.csv` | 480 attempted substitutions leaving the list, including direct clashes |

`start-44/patches.csv` lists the 32 examples and the original patch. A cut such as `1/104/107/248` means side 1, tile 104 and parameter 107/248. Side and tile indices start at zero. Bit positions in the paper start at one.

## Optional regression suite for Section 4

Install OR-Tools in a separate Python environment. No claim elsewhere in this draft depends on these counts.

~~~sh
python -m pip install ortools==9.15.6755
python code/results/rigidity/run_all.py --extended
~~~

The default suite checks 31 cases. The extended suite adds eight. It compares all returned vertex sets with the explicit constructions. CP-SAT provides no proof trace of exhaustiveness for these tests.

## Optional search sources

The C# programs in the `generate/` subdirectories of crossing-words and start-44 are discovery tools. They use finite windows, integer arithmetic and budgets. Run them in a scratch copy of the corresponding directory, with a C# compiler providing `csc`. Each command below assumes that its input files are in the current directory. For the word search, copy `alphabet.py` from the parent alongside the sources first.

~~~sh
csc /nologo /optimize+ /out:tree.exe cert.cs
csc /nologo /optimize+ /out:rules.exe dag.cs
python alphabet.py
./tree.exe a12 0 141 38 550 0 w12.txt
~~~

For an example rule search save the single word `aaabccc` in `one.txt` as ASCII and run `./rules.exe a12 0 141 30 180000 3 one.txt`. For start 44 use its own directory.

~~~sh
csc /nologo /optimize+ /out:fill44.exe fill44.cs
./fill44.exe a44 60 141 49 1300 105 joint1.in
~~~

The arguments after the branch give the horizontal bounds, maximum height, budget, priority and input file. The joint input filenames use zero-based indices. A line marked X proposes a contradiction. It requires separate verification. Timeouts, partial fills and generation errors do not certify exclusions. These examples illustrate individual searches. The archived proofs came from multiple runs and parameter settings. Replaying a proof and regenerating it byte for byte are separate tasks.

## Second RUP replay

The default run includes `python -I -S code/common/recover_rup.py`. Add `--export` to this command separately to save regenerated proofs in `generated/rup/`. It discards the order of hints, retains their set and recomputes a conflict from residual clauses. It assumes the same initial clauses and lemmas. The geometric checks remain essential. The original SAT discovery runs are not required and the script does not rediscover the lemmas.

## Lean

From the repository root, use the toolchain pinned in lean/lean-toolchain (4.38.0-rc1). The cache command needs network access on the first run unless the locked dependencies are already available.

~~~sh
cd lean
lake exe cache get
lake build
python -I -S ../code/lean/audit.py
python -I -S ../code/lean/geometry/run_all.py --project .
cd ..
~~~

Run the commands in the pinned toolchain environment. The two audit scripts use only Python's standard library. The first checks ten declarations in the Lake project and five in Boundary423.lean. The second rebuilds the geometry sources and checks 526 reports. All reports must use only propext, Classical.choice and Quot.sound. The 541 reports include supporting lemmas. They do not count independent results.

For a core-only run, enter code/lean/geometry and run `python -I -S run_all.py`. It checks 514 reports. The additional 12 reports require the built Lake project and include the general real theorem. Generated files stay in the ignored .build directory.

| Claim | Lean entry point | Scope |
| --- | --- | --- |
| R02, R05 | [RealRigidity](../code/lean/geometry/RealRigidity.lean), [GridExistence](../code/lean/geometry/GridExistence.lean) | The short-length arithmetic is supplied by the Lake project. Uniqueness concerns regions. The grid list has length k². |
| B01, B04 | [FromTiling](../code/lean/geometry/FromTiling.lean) | The dissection supplies the selected run and the inventory of three length-15 edges. |
| B02, B03 | [TrapezoidBlock](../code/lean/geometry/TrapezoidBlock.lean) | All 13 trapezoid exclusions and the resulting H(4) grid. |
| B05 | [EightOffsets](../code/lean/geometry/EightOffsets.lean) | All 21 grid exclusions. The conclusion asserts existence of a suitable directed reading. |
| D01 | [MinimumClasses](../code/lean/geometry/MinimumClasses.lean) | Given nine covering conditions, at least five classes and the eight masks at equality. The derivation of the conditions is outside this proof. |

See the [rigidity proof map](../code/lean/geometry/rigidity.md) and [block proof map](../code/lean/geometry/block.md). Both GitHub workflows run on pushes and pull requests.

### Standalone verification of Section 6

The release asset `Block06.zip` contains the exact reduction in isolation. Extract it and run `python -I -S run_all.py` inside its Block06 directory with the pinned Lean toolchain. This checks 185 modules and 217 axiom reports, already counted in the repository audit. The attached `Block06-audit.txt` records a clean run. The two input sets have 34 compressed traces in total. The repository reads them from `certificates/forced-block/`. The standalone package keeps them in `raw/` and `grid_raw/`. Both runners regenerate and compare the Lean input files before checking the proofs. The logical results concern the data checked by the Lean kernel. Python checks the mapping from gzip archives to generated sources.

## Timing and positive controls

Two clean runs of the draft 4 Python suite took 123 s and 217 s. These are individual observations, not time limits. Machine, system load and interpreter affect the timing. Draft 5 adds six directed boundary checks per strip witness for L01, L02, L03 and B12. These controls can reveal a contradiction on a known tiling. They cannot establish a universal statement.

## Earlier benchmarks

On Linux with GNU C++17 run `python code/results/prior-checks/regenerate.py` to compile the optional filters in a temporary directory, repeat P01 and compare the regenerated 284 catalogue with the archived input. Compilation and solver discovery are outside continuous integration. The archived results are in [minimum-runs.csv](minimum-runs.csv). [search-limits.csv](search-limits.csv) records the historical budget stops in N01. Neither table serves as a proof.

## Build the paper

Run `pdflatex -halt-on-error report/main.tex` twice at the root. The combined PDF contains §§1–13 and Appendices A–G. The standard-library replays do not depend on the LaTeX build.
