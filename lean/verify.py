"""Build v3 in a new directory, replay all constants, and inspect proof dependencies."""
import argparse, contextlib, concurrent.futures, hashlib, os, shutil, subprocess, sys, tempfile, time
from pathlib import Path
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--packages", type=Path)
p.add_argument("--lean", default="lean")
p.add_argument("--work", type=Path, help="Parent directory for an isolated build")
p.add_argument("--jobs", type=int, default=2, help="Number of simultaneous Lean processes")
p.add_argument("--keep-build",action="store_true",help="Retain the fresh directory for inspecting proof dependencies")
args = p.parse_args()
if args.jobs < 1:
    p.error("--jobs must be positive")
shared = Path(__file__).resolve().parent
root = shared/"Direct"
packages = (args.packages or shared/".lake/packages").resolve()
if not (packages/"mathlib/.lake/build/lib/lean/Mathlib").is_dir():
    raise SystemExit("Pass --packages pointing at the directory containing mathlib and its Lake dependencies.")
if (packages/"mathlib/.git").exists():
    rev = subprocess.check_output(["git","-C",str(packages/"mathlib"),"rev-parse","HEAD"],text=True).strip()
    if rev != "0df444a360eaa60ab8c11dca51a86af692955474":
        raise SystemExit("Different Mathlib revision: " + rev)
    print("Mathlib", rev, flush=True)
else:
    print("Using prebuilt packages without Git metadata. Verify their origin separately.", flush=True)
tools = Path(subprocess.check_output([args.lean, "--print-prefix"],text=True).strip())/"bin"
ext = ".exe" if os.name == "nt" else ""
lean = str(tools/("lean"+ext))
version = subprocess.check_output([lean,"--version"],text=True).strip()
if "version 4.33.1," not in version:
    raise SystemExit("Use Lean 4.33.1")
print(version, flush=True)
start = time.monotonic()
modules = {q.stem:q for q in root.glob("*.lean") if q.stem != "Route"}
modules["TCS178"] = shared/"TCS178.lean"
definitions = ["Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations","Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata"]
for dep in definitions:
    modules[dep] = shared/(dep.replace(".", "/") + ".lean")
options = dict(prefix="direct178-v3-",dir=args.work)
directory = (contextlib.nullcontext(tempfile.mkdtemp(**options))
             if args.keep_build else tempfile.TemporaryDirectory(**options))
with directory as tmp:
    if args.keep_build:
        print("Build directory",tmp,file=sys.stderr,flush=True)
    out = Path(tmp).resolve()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[out]+sorted(packages.glob("*/.lake/build/lib/lean")))),
               LEAN_NUM_THREADS="3")
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_PATH_PREPEND", None)
    env["PATH"] = str(tools)+os.pathsep+env["PATH"]
    shutil.copyfile(root/"Route.lean",out/"Route.lean")
    print(hashlib.sha256((out/"Route.lean").read_bytes()).hexdigest(), "Route.lean", flush=True)
    graph = {}
    for key, src in sorted(modules.items()):
        dst = out/(key.replace('.', '/')+'.lean')
        dst.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(src,dst)
        print(hashlib.sha256(dst.read_bytes()).hexdigest(), dst.relative_to(out).as_posix(), flush=True)
        graph[key] = []
        for line in dst.read_text(encoding="utf8").splitlines():
            if line.startswith("import "):
                for dep in line.split()[1:]:
                    if dep in modules:
                        graph[key].append(dep)
                    elif dep.split(".")[0] not in ("Mathlib","Std","Lean"):
                        raise SystemExit("External local import: "+dep)
    closure = set()
    def visit(name):
        if name not in closure:
            closure.add(name)
            for dep in graph[name]:
                visit(dep)
    visit("DirectAudit")
    print("Checking",len(closure),"modules in the DirectAudit import closure.",flush=True)
    if set(graph) != closure:
        raise SystemExit("Unreachable modules: "+str(set(graph)-closure))
    def run(cmd, label):
        r = subprocess.run(cmd, cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = r.stdout.decode("utf-8",errors="replace").strip()
        print(label,"exit="+str(r.returncode),log,flush=True)
        if label == "DirectAudit" and not r.returncode:
            banner = f"Axiom check passed for {len(closure)-1} imported project modules,"
            if banner not in log:
                raise SystemExit("Audit module inventory mismatch")
        r.check_returncode()
    def build(name):
        stem = name.replace(".", "/")
        run([lean,"-j","3","-s","65536","-DwarningAsError=true","-o",stem+".olean",stem+".lean"],name)
    done = set()
    pending = set(graph)
    running = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            for name in sorted(pending):
                if set(graph[name]) <= done:
                    pending.remove(name)
                    running[pool.submit(build,name)] = name
            if not running:
                raise SystemExit("Cycle in direct source imports")
            for task in concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED).done:
                task.result()
                done.add(running.pop(task))
    print("BEGIN independent kernel replay",flush=True)
    run([str(tools/("leanchecker"+ext)), "--fresh", "-v", "DirectAudit"], "DirectAudit kernel replay")
    run([lean,"-j","3","-s","65536","-DwarningAsError=true","Route.lean"], "Proof dependency checks")
    print("VERIFIED",len(done),"modules plus Route.lean in %.1fs" % (time.monotonic()-start),flush=True)
