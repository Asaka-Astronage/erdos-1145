"""Build the project, check the exported theorems' axioms, and optionally replay the proof."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
THEOREMS = [
    "Erdos1145.Construction.A_infinite",
    "Erdos1145.Construction.B_infinite",
    "Erdos1145.Construction.rank_ratio",
    "Erdos1145.Construction.eventual_coverage",
    "Erdos1145.Construction.near_count",
    "Erdos1145.Construction.Far.far_count",
    "Erdos1145.Construction.representation_bound",
    "Erdos1145.Construction.erdos_sarkozy_counterexample",
    "Erdos1145.not_erdos1145Prop",
]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independent", action="store_true",
                        help="export the terminal proofs and replay them using lean4lean")
    args = parser.parse_args()
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as scratch:
        audit = Path(scratch) / "Audit.lean"
        audit.write_text("import FormalStatement\n" + "\n".join(
            f"#print axioms {name}" for name in THEOREMS) + "\n", encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(audit)], cwd=ROOT, check=True,
                                capture_output=True, text=True)
        print(result.stdout, end="")
        for name in THEOREMS:
            match = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
            if match:
                unexpected = {a.strip() for a in match[1].split(",") if a.strip()} - STANDARD
                if unexpected:
                    raise SystemExit(f"Unexpected axioms for {name}: {sorted(unexpected)}")
            elif f"'{name}' does not depend on any axioms" not in result.stdout:
                raise SystemExit(f"Missing axiom report for {name}")
        if args.independent:
            export = Path(scratch) / "proof.export"
            with export.open("wb") as handle:
                subprocess.run(["lake", "env", "leanexport", "FormalStatement", "--",
                                THEOREMS[-1], THEOREMS[-2], THEOREMS[-3]], stdout=handle,
                               cwd=ROOT, check=True)
            subprocess.run(["lake", "env", "lean4lean", "--import", str(export)], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
