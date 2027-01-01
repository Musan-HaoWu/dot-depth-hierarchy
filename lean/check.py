"""Check the frozen v3 sources against a build log and, when present, the paper."""
import argparse
import hashlib
import re
from pathlib import Path

root = Path(__file__).resolve().parent
repo = root.parent


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_manifest(base, name):
    lines = (root / name).read_text(encoding="utf-8").splitlines()
    for line in lines:
        digest, rel = line.split("  ", 1)
        file = base / rel
        require(file.is_file() and sha(file) == digest, f"Changed or missing file {file}")
    print(f"{name} matches {len(lines)} files.")


def check_log(logfile):
    log = logfile.read_text(encoding="utf-8")
    entries = re.findall(r"^([0-9a-f]{64}) (\S+\.lean)$", log, re.M)
    hashes = {name: h for h, name in entries}
    sources = {"TCS178.lean": root / "TCS178.lean"}
    direct = list((root / "Direct").glob("*.lean"))
    sources.update({p.name: p for p in direct})
    sources.update({p.relative_to(root).as_posix(): p for p in (root / "Definitions").rglob("*.lean")})
    require(len(entries) == len(sources) and hashes.keys() == sources.keys(),
            "Module inventory differs from the verification log.")
    roots = set(re.findall(r'^  "([A-Za-z0-9_]+)",?$', (root / "lakefile.toml").read_text(), re.M))
    require(roots == {p.stem for p in direct if p.stem != "Route"},
            "Lake module inventory differs from the local sources.")
    for name, file in sources.items():
        require(sha(file) == hashes[name], f"Stale log for {name}")
        if name != "Route.lean":
            mod = name[:-5].replace("/", ".")
            require(re.search("^" + re.escape(mod) + r" exit=0 ", log, re.M),
                    f"Missing compile result for {mod}")
        forbid = r"\b(sorry|sorryAx|admit|native_decide)\b|^\s*(?:axiom|postulate)\s"
        require(not re.search(forbid, file.read_text(encoding="utf-8"), re.M), f"Review {name}")

    imported = len(sources) - 2
    markers = [
        f"Axiom check passed for {imported} imported project modules,",
        "DirectAudit kernel replay exit=0 replaying DirectAudit with --fresh",
        "Proof dependency checks exit=0",
        f"VERIFIED {len(sources)-1} modules plus Route.lean",
    ]
    for key in markers:
        require(key in log, f"Missing verification result {key}")
    require("sorryAx" not in log and "error:" not in log, "Unexpected diagnostic in verification log.")
    roots = [
        "TCS500.Atlas.TCS6561",
        "DirectTests.Finite.uniform_machine",
        "DirectTests.Finite.membership",
        "DirectTests.Finite.covering",
        "DirectTests.Finite.Query.arbitrary_base",
    ]
    common = [
        "Direct.Rows.Table.sound",
        "Direct.Graded.Frame.normalize",
        "Direct.Limits.System.readSaturated",
        "Direct.Limits.System.Cuts.splitCut",
        "TCS178.jointSplit",
        "Direct.Limits.Stage.idealHeight",
        "Direct.Products.Tower.uniformCoverage",
        "Direct.Products.balancedDemand",
        "Direct.Products.alternatingPieces",
        "Direct.Products.singlePieces",
        "Direct.Products.absorb_power",
        "Direct.Products.score_gain",
        "Direct.Limits.readyCorrection",
        "Direct.Limits.Task.combineProducts",
        "Direct.Resolution.select",
    ]
    for endpoint in roots:
        require(f"Body checks passed for {endpoint}" in log, f"Missing proof check for {endpoint}")
        for lemma in common:
            term = f"Proof path from {endpoint} to {lemma}"
            require(term in log, f"Missing {term}")
    for endpoint in roots + ["DirectTests.Finite.Query.decide",
                             "DirectTests.Finite.Query.finite_tests",
                             "DirectTests.Finite.Rates.uniform"]:
        line = f"'{endpoint}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        require(line in log, f"Unexpected axioms for {endpoint}")
    imports = {m for f in sources.values() for line in f.read_text().splitlines()
               if line.startswith("import Mathlib") for m in line.split()[1:] if m.startswith("Mathlib")}
    require(sorted(imports) == (root / "mathlib-imports.txt").read_text().splitlines(),
            "The list of Mathlib imports is stale.")
    print(f"{len(sources)} Lean files, the audit and all five proof dependency checks agree with {logfile.name}.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path, default=root / "verification.log")
    parser.add_argument("--paper", action="store_true", help="Require the corresponding manuscript and PDF")
    args = parser.parse_args()
    check_log(args.log)
    check_manifest(root, "SHA256SUMS")
    if args.paper or (repo / "paper/paper.tex").exists():
        check_manifest(repo, "paper-sha256.txt")
