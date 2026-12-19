# Lean 4 formalization (partial)

This folder holds a Lean 4 + Mathlib project. It checks a small, purely arithmetic
part of the report. **No file contains `sorry`.** `Erdos634/Audit.lean` prints the axioms
of every theorem during the build, so any gap would show up as `sorryAx`.

## Build

```sh
lake exe cache get   # downloads compiled Mathlib, no local Mathlib build
lake build
```

On Windows, `setup.ps1` installs `elan` if needed and runs both commands.
`lean-toolchain` and `lake-manifest.json` pin the Lean and Mathlib versions.

## What is formalized

| Theorem | File | Claim in `docs/claims.csv` | What exactly is checked |
|---|---|---|---|
| `Arith.no_partition_11` | `Arith.lean` | K05 | No `x,y,z ≥ 0` with `4x+15y+16z = 11`. |
| `Arith.base_141` | `Arith.lean` | B04 (scope note) | `4x+15y+16z = 141` implies `y = 3` or `y = 7`. |
| `Arith.base_141_of_four_16` | `Arith.lean` | B04 | If moreover `z ≥ 4`, then `y = 3`. |
| `Arith.partition_4j`, `partition_15j`, `partition_16j` | `Arith.lean` | R02 for `(e,f) = (1,4)` | For `j ≤ 3`: lengths `4j`, `15j` have only the pure partition; `16j` uses no 15. |
| `Arith.partition_60` | `Arith.lean` | L05, O01 (length-60 side) | `4x+15y+16z = 60` implies `y = 0` or `(x,y,z) = (0,4,0)`. |
| `Arith.partition_75` | `Arith.lean` | O02 (bank of length 75) | `4x+15y+16z = 75` implies `y = 1` or `y = 5`. |
| `Arith.side_multiple_64` | `Arith.lean` | O09 (arithmetic core) | `64·D = 47·L` implies `L % 64 = 0`. |
| `ShortLengths.short_lengths` (`short_a`, `short_b`, `short_c`) | `ShortLengths.lean` | R02 | Lemma 4.2 for all coprime `0 < e < f`, `a = ef`, `b = f²−e²`, `c = f²`, `1 ≤ j < f`. The parts `short_a/b/c` also allow `j = 0`. |

The proofs in `ShortLengths.lean` follow the written proof of Lemma 4.2
(`report/sections/04-rigidity.tex`): reduction modulo `f`, coprimality, then size bounds.

## Geometry and remaining scope

This Lake package supplies the arithmetic used by the [geometry modules](../code/lean/geometry/). Follow the [full audit instructions](../docs/verification.md#lean) to check Theorem 4.1 over the reals and the eight-offset theorem. Running Lake alone checks only this package.

The geometry audit now includes the derivation of the selected run and both families of exclusion certificates. The chord obstruction still uses a written geometric argument. The Python checkers for Sections 5–10 remain available separately.
