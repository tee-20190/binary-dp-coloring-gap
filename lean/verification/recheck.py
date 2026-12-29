"""Rebuild the proofs from the committed pins and check them. Does not publish or submit anything.

usage: python3 -B verification/recheck.py [--no-sandbox] [--logs DIR]

Steps: Mathlib cache, full build, axiom reports, kernel replay of every module of this package,
and Comparator with the two independent kernels bundled with Lean (NanoDa and con-ron).

Comparator isolates the build with bubblewrap. Some containers cannot create user namespaces.
--no-sandbox drops the isolation there. Use it only in a disposable environment and for source
code that you trust.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
UPSTREAM = "PFR_conjecture"


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def audit(text, count):
    records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    require(len(records) == len({n for n, _ in records}) == count, f"Expected {count} distinct axiom reports.")
    for name, deps in records:
        require({x.strip() for x in deps.split(",")} == ALLOWED, f"Unexpected axioms for {name}.")
    return {n for n, _ in records}


def run(*cmd, capture=False):
    print("+", *cmd, flush=True)
    return subprocess.run(cmd, cwd=ROOT, check=True, text=True, encoding="utf8",
                          stdout=subprocess.PIPE if capture else None).stdout


def replay(module):
    proc = subprocess.run(["lake", "env", "leanchecker", module], cwd=ROOT, text=True, encoding="utf8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return module, proc.returncode, proc.stdout.strip()[:300]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--no-sandbox", action="store_true")
    ap.add_argument("--logs", type=Path)
    args = ap.parse_args()
    setup = json.loads((ROOT / "comparator.json").read_text(encoding="utf8"))
    targets = set(setup["theorem_names"])
    require(set(setup["permitted_axioms"]) == ALLOWED and len(setup["theorem_names"]) == len(targets) == 32
            and not setup.get("definition_names"), "Unexpected comparison setup.")
    for command in ("lake", "lean") + (() if args.no_sandbox else ("bwrap",)):
        require(shutil.which(command), f"Missing {command}.")
    version = run("lean", "--version", capture=True).strip()
    require("version 4.36.0," in version, "Expected Lean 4.36.0.")
    prefix = Path(run("lean", "--print-prefix", capture=True).strip())
    manifest = (ROOT / "lake-manifest.json").read_bytes()

    run("lake", "exe", "cache", "get")
    run("lake", "build", "BinaryDPGap", "BinaryDPGapPFR", "Solution", "Challenge")
    require((ROOT / "lake-manifest.json").read_bytes() == manifest, "The build changed the dependency pins.")

    reports = {}
    for name, count in (("Audit.lean", 25), ("with_pfr/Audit.lean", 8)):
        reports[name] = run("lake", "env", "lean", name, capture=True)
        print(reports[name], end="")
    names = audit(reports["Audit.lean"], 25) | audit(reports["with_pfr/Audit.lean"], 8)
    require(names == targets | {UPSTREAM}, "The axiom reports and the comparison targets differ.")

    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    modules = [".".join(p.relative_to(ROOT).with_suffix("").parts) for p in sorted((ROOT / "BinaryDPGap").glob("*.lean"))]
    modules.append("BinaryDPGapPFR.Instantiate")
    with ThreadPoolExecutor(4) as pool:
        kernel = list(pool.map(replay, modules))
    lines = [f"{m} exit {rc} {out}".rstrip() for m, rc, out in kernel]
    lines.append(f"modules not passing: {sum(rc != 0 for _, rc, _ in kernel)}")
    print("\n".join(lines), flush=True)
    require(all(rc == 0 for _, rc, _ in kernel), "The kernel replay failed.")

    setup["external_kernels"] = {"nanoda": [str(prefix / "bin/nanoda_bin")], "con-ron": [str(prefix / "bin/con-ron")]}
    with tempfile.TemporaryDirectory() as tmp:
        config = Path(tmp) / "comparator.json"
        config.write_text(json.dumps(setup), encoding="utf8")
        run("lake", "comparator", "--config", str(config), *(["--inadvisably-no-sandbox"] if args.no_sandbox else []))

    if args.logs:
        args.logs.mkdir(parents=True, exist_ok=True)
        def save(name, title, body):
            (args.logs / name).write_text(f"# {title}\n# {version}\n{body.rstrip()}\n", encoding="utf8", newline="\n")
        save("axioms.log", "lake env lean Audit.lean", reports["Audit.lean"])
        save("axioms_pfr.log", "lake env lean with_pfr/Audit.lean", reports["with_pfr/Audit.lean"])
        save("kernel_recheck.log", "lake env leanchecker, one module at a time", "\n".join(lines))
    print("ALL CHECKS PASSED. Registry review and registration are separate.")


if __name__ == "__main__":
    main()
