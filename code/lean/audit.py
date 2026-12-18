"""Check a fresh Lean axiom report after the project has built."""
from pathlib import Path
import re
import subprocess

project = Path(__file__).resolve().parents[2] / "lean"
audit = project / "Erdos634" / "Audit.lean"
boundary = Path(__file__).with_name("Boundary423.lean").resolve()
def declarations(source):
    return re.findall(r"^#print axioms (\S+)$", source.read_text(encoding="utf8"), re.M)


lake_names = set(declarations(audit))
core_names = {"Boundary423." + name for name in declarations(boundary)}
if len(lake_names) != 10 or len(core_names) != 5:
    raise ValueError("The audit must include ten Lake and five standalone declarations")
expected = lake_names | core_names
allowed = {"propext", "Classical.choice", "Quot.sound"}


def check(report):
    results = {}
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for name, items in re.findall(pattern, report):
        if name in results:
            raise ValueError(f"Duplicate report for {name}")
        axioms = {x.strip() for x in items.split(",") if x.strip()}
        if axioms - allowed:
            raise ValueError(f"Unexpected axioms for {name}: {axioms - allowed}")
        results[name] = axioms
    if len(expected) != 15 or results.keys() != expected:
        raise ValueError(f"Expected 15 reports, got {len(results)}. Differences: {expected ^ results.keys()}")
    print("All 15 reports use only permitted axioms.")


def run(command):
    result = subprocess.run(
        command, cwd=project, stdout=subprocess.PIPE, encoding="utf8",
    )
    print(result.stdout, end="")
    result.check_returncode()
    return result.stdout


if __name__ == "__main__":
    main_report = run(["lake", "env", "lean", "Erdos634/Audit.lean"])
    core_report = run(["lean", str(boundary)])
    check(main_report + "\n" + core_report)
