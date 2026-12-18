# Public review draft 5

The GitHub prerelease v0.5.0-review records the 18 December 2026 version by J.J.Tébar. The PDF is a release asset. Use the source archive or clone the tagged commit to run the checks. The public version updates authorship and citation metadata. Its mathematical results and proof files match the audited draft 5.

## Reproducing the snapshot

Follow the [verification instructions](verification.md). The root SHA256.txt lists the distributed source files other than itself. The [evidence inventory](manifest.csv) gives sizes and digests for individual inputs. Paths are relative to the containing folder. The Lean sources are ordinary files, with Mathlib pinned in the lock file. Compiled dependencies and generated tables are excluded.

## Before a later archival release

1. Record expert review of the geometric reductions and any corrections. Repeat the optional C++ filters in a compatible environment.
2. Update the version, citation and paper. Include an archive DOI only after it has been assigned.
3. Refresh the individual manifests, evidence inventory and root manifest. Check that the release tree contains no embedded repositories or private paths.
4. Test a clean checkout and confirm both CI jobs. Attach the matching preprint and record the MIT and CC BY 4.0 licensing scopes when archiving.

This draft makes no claim to settle the specified triangle or the question of all tile counts.
