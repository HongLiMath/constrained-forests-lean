"""Fresh Lean kernel replay. Only the Lean core distribution is needed."""
from pathlib import Path
import argparse, os, re, shutil, subprocess, tempfile, concurrent.futures
ROOT = Path(__file__).resolve().parent
RUNTIME = ROOT.parent.parent/"tmp"/"lean-4.25.2-windows"/"bin"/"lean.exe"
parser = argparse.ArgumentParser()
parser.add_argument("--lean", help="path to lean 4.25.2")
parser.add_argument("--jobs", type=int, default=2, help="simultaneous Lean processes")
parser.add_argument("--target", nargs="*", help="only this list of modules and dependencies")
parser.add_argument("--log",type=Path,help="file for the build report")
args=parser.parse_args()
lean=args.lean or (str(RUNTIME) if RUNTIME.is_file() else shutil.which("lean"))
if not lean:
    raise SystemExit("Provide Lean 4.25.2 via PATH or --lean")
source = {p.stem:p.read_text(encoding="utf-8") for p in ROOT.glob("*.lean")}
needed={}
def visit(name, path=()):
    if name in path: raise RuntimeError(f"Cycle involving {name}")
    if name in needed: return
    txt=source[name]
    deps=set(re.findall(r"(?m)^import\s+(\w+)\s*$",txt)) - {"Init"}
    for dep in sorted(deps): visit(dep, path+(name,))
    needed[name]=deps
for m in args.target or sorted(source): visit(m)
def audit(name):
    txt = re.sub(r"(?s)/-.*?-/|(?m:--[^\n]*)"," ",source[name])
    banned = r"\b(sorry|sorryAx|admit|axiom|unsafe|opaque|native_decide|implemented_by|extern|run_tac|run_cmd|skipKernelTC|ofReduceBool)\b"
    m = re.search(banned,txt)
    if m: raise ValueError(f"{name}: review {m[0]}")
for m in needed: audit(m)
lines=[]
def emit(s):
    lines.append(s)
    print(s,flush=True)
emit(subprocess.check_output([lean,"--version"],text=True).strip())
with tempfile.TemporaryDirectory(prefix="cf-oleans-") as tmp:
    build=Path(tmp)
    env={**os.environ,"LEAN_PATH":tmp}
    def check(name):
        cmd=[lean,"-DwarningAsError=true","-o",str(build/f"{name}.olean"),name+".lean"]
        p=subprocess.run(cmd,cwd=ROOT,env=env,capture_output=True,encoding="utf-8",errors="replace")
        log=(p.stdout+p.stderr).strip()
        if p.returncode or "sorryAx" in log:
            raise RuntimeError(f"{name} failed\n{log}")
        return log
    done=set()
    running={}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while len(done)<len(needed):
            ready=sorted(name for name,deps in needed.items()
                         if name not in done and name not in running.values() and deps<=done)
            for name in ready[:args.jobs-len(running)]:
                running[pool.submit(check,name)]=name
            finished,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
            for job in finished:
                name=running.pop(job)
                out=job.result()
                emit("PASS "+name+".lean")
                if out: emit(out)
                done.add(name)
emit(f"Kernel replay completed for {len(done)} modules. Explicit hypotheses must be inspected separately.")
if args.log: args.log.write_text("\n".join(lines)+"\n",encoding="utf-8")
