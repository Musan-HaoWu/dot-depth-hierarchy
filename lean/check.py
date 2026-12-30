"""Check the frozen v2 sources against a build log and, when present, the paper."""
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
    extra = list((root / "Supplement").glob("*.lean"))
    sources.update({p.name: p for p in direct + extra})
    sources.update({p.relative_to(root).as_posix(): p for p in (root / "Definitions").rglob("*.lean")})
    require(len(entries) == len(sources) and hashes.keys() == sources.keys(),
            "Module inventory differs from the verification log.")
    roots = set(re.findall(r'^  "([A-Za-z0-9_]+)",?$', (root / "lakefile.toml").read_text(), re.M))
    require(roots == {p.stem for p in direct + extra if p.stem != "Route"},
            "Lake module inventory differs from the local sources.")
    for name, file in sources.items():
        require(sha(file) == hashes[name], f"Stale log for {name}")
        if name != "Route.lean":
            mod = name[:-5].replace("/", ".")
            require(re.search("^" + re.escape(mod) + r" exit=0 ", log, re.M),
                    f"Missing compile result for {mod}")
        forbid = r"\b(sorry|sorryAx|admit|native_decide)\b|^\s*axiom\s"
        require(not re.search(forbid, file.read_text(encoding="utf-8"), re.M), f"Review {name}")
    def audit_names(file):
        names = file.read_text().split("def checkedNames", 1)[1].split("]", 1)[0]
        return re.findall(chr(96) + r"([\w.]+)", names)

    core = audit_names(root / "Direct/DirectAudit.lean")
    supplement = audit_names(root / "Supplement/SupplementAudit.lean")
    audited = core + supplement
    require(len(audited) == len(set(audited)), "The audit list has repeated entries.")
    markers = [
        f"Verified {len(core)} direct results.",
        f"Verified {len(supplement)} supplementary results and both proof paths.",
        "SupplementAudit kernel replay exit=0 replaying SupplementAudit with --fresh",
        f"VERIFIED {len(extra)} supplementary modules.",
        "DirectAudit kernel replay exit=0 replaying DirectAudit with --fresh",
        "Proof dependency checks exit=0",
        f"VERIFIED {len(sources)-1-len(extra)} modules plus Route.lean",
    ]
    for key in markers:
        require(key in log, f"Missing verification result {key}")
    require("sorryAx" not in log and "error:" not in log, "Unexpected diagnostic in verification log.")
    for endpoint in ("TCS500.Atlas.TCS6561", "DirectTests.Finite.uniform_machine"):
        require(f"{endpoint} uses universal trees and avoids the previous sufficiency proofs." in log,
                f"Missing proof dependency check for {endpoint}")
        require(f"'{endpoint}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,
                f"Unexpected axioms for {endpoint}")
    for endpoint in ("TCS500.Atlas.TCS6561ByChain", "DirectTests.Finite.uniformByChain"):
        require(f"{endpoint} uses the repeated top-grade chain independently of the branching proof." in log,
                f"Missing independent chain proof for {endpoint}")
        require(f"'{endpoint}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,
                f"Unexpected axioms for {endpoint}")
    for endpoint in ("Direct.Limits.System.byStability", "DirectTests.Finite.ParityDFA.parityGap"):
        require(f"'{endpoint}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,
                f"Unexpected axioms for {endpoint}")
    for lemma in ("Direct.Graded.Frame.universal", "Direct.Limits.System.commonAnnotation",
                  "Direct.commonWitness", "Direct.Limits.System.jointRoot", "Direct.SplitSystem.uniform",
                  "TCS178.Blocks.partition", "Direct.Products.Tower.uniformCoverage",
                  "Direct.Tower.eventual_reference", "Direct.Selection.badIntervals"):
        require(f" {lemma} both " in log, f"Missing shared proof dependency {lemma}")
    print(f"{len(sources)} Lean sources and {len(audited)} audited theorems agree with {logfile.name}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path, default=root / "verification.log")
    parser.add_argument("--paper", action="store_true", help="Require the corresponding manuscript and PDF")
    args = parser.parse_args()
    check_log(args.log)
    check_manifest(root, "SHA256SUMS")
    if args.paper or (repo / "paper/paper.tex").exists():
        check_manifest(repo, "paper-sha256.txt")
