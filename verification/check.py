#!/usr/bin/env python3
"""Rebuild the #1145 Lean modules and audit their exported theorem dependencies."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = (
    "CoverageInterval", "CoverageFilter", "FixedPair", "NearbyEstimates",
    "NearbyWidth", "CoverageSlopes", "TagDensity", "FarFold", "FarTag", "NearbyBridge", "NearbyCount",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(lean, checker, independent):
    lean = shutil.which(lean)
    if lean is None:
        raise SystemExit("Lean 4 is required. Supply the executable with --lean.")
    subprocess.run([lean, "--version"], check=True)
    with tempfile.TemporaryDirectory(prefix="erdos1145-") as temp:
        build = Path(temp)
        sysroot = subprocess.check_output([lean, "--print-prefix"], text=True).strip()
        env = dict(
            os.environ, LEAN_PATH=str(build), LEAN_SYSROOT=sysroot,
            PATH=os.pathsep.join([str(Path(sysroot) / "bin"), os.environ.get("PATH", "")]),
        )
        theorems = []
        for module in MODULES:
            source = ROOT / f"{module}.lean"
            contents = source.read_text(encoding="utf-8")
            namespaces = []
            for line in contents.splitlines():
                if line.startswith("namespace "):
                    namespaces.append(line.split()[1])
                elif line.startswith("end ") and namespaces:
                    namespaces.pop()
                elif line.startswith("theorem "):
                    theorems.append(".".join([*namespaces, line.split()[1]]))
            subprocess.run(
                [lean, "-DwarningAsError=true", "-o", str(build / f"{module}.olean"), source.name],
                cwd=ROOT, env=env, check=True,
            )
        audit = build / "Audit.lean"
        audit.write_text(
            "".join(f"import {module}\n" for module in MODULES)
            + "".join(f"#print axioms {name}\n" for name in theorems),
            encoding="utf-8",
        )
        report = subprocess.check_output(
            [lean, "-DwarningAsError=true", audit.name], cwd=build, env=env, text=True,
        )
        observed = {}
        for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report):
            observed[name] = {item.strip() for item in axioms.split(",") if item.strip()}
        for name in re.findall(r"'([^']+)' does not depend on any axioms", report):
            observed[name] = set()
        if set(theorems) != set(observed):
            raise SystemExit(f"Incomplete axiom audit. Lean output:\n{report}")
        for name, axioms in observed.items():
            if unexpected := axioms - STANDARD_AXIOMS:
                raise SystemExit(f"{name} uses additional axioms: {sorted(unexpected)}")
        if checker:
            subprocess.run([checker, "--verbose", *MODULES], cwd=build, env=env, check=True)
        if independent:
            bindir = Path(sysroot) / "bin"
            export = build / "proofs.export"
            with export.open("wb") as handle:
                subprocess.run([bindir / "leanexport", *MODULES, "--", *theorems],
                               cwd=build, env=env, stdout=handle, check=True)
            subprocess.run([bindir / "lean4lean", "--import", str(export)],
                           cwd=build, env=env, check=True)
        print(f"{len(MODULES)} modules compiled; {len(observed)} exported theorems passed the axiom audit.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4 executable (default: lean on PATH)")
    parser.add_argument("--checker", help="Optional matching leanchecker executable for kernel replay")
    parser.add_argument("--independent", action="store_true",
                        help="Export the theorem dependencies and check them with lean4lean")
    args = parser.parse_args()
    check(args.lean, args.checker, args.independent)
