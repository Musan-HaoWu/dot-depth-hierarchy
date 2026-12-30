"""Compile the two supplementary proofs in the verified core build directory."""
import hashlib
import shutil
from pathlib import Path


def check_supplement(out, lean, checker, run):
    source = Path(__file__).resolve().parent / "Supplement"
    order = ["StableAF", "TreeLayer", "TreeJoin", "TreeStability",
             "ParityStage", "ParityDFA", "ParityPowers", "ParityExample", "SupplementAudit"]
    if {p.stem for p in source.glob("*.lean")} != set(order):
        raise SystemExit("Unexpected supplementary module inventory")
    for name in order:
        src = source / (name + ".lean")
        dst = out / src.name
        shutil.copyfile(src, dst)
        print(hashlib.sha256(dst.read_bytes()).hexdigest(), src.name, flush=True)
        for line in dst.read_text(encoding="utf-8").splitlines():
            if line.startswith("import "):
                for dep in line.split()[1:]:
                    if dep.startswith("Lean."):
                        continue
                    if not (out / (dep + ".olean")).is_file():
                        raise SystemExit(f"Missing dependency of {name}: {dep}")
        run([lean, "-j", "3", "-s", "65536", "-DwarningAsError=true",
             "-o", name + ".olean", src.name], name)
    run([checker, "--fresh", "-v", "SupplementAudit"], "SupplementAudit kernel replay")
    print("VERIFIED", len(order), "supplementary modules.", flush=True)
