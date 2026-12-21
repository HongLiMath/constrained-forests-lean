"""Recheck the Lean file and the exact-arithmetic cross-checks locally."""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
TEMP = ROOT.parent.parent / "tmp"
parser = argparse.ArgumentParser()
parser.add_argument("--lean", help="path to the Lean 4.25.2 executable")
parser.add_argument("--z3", help="path to the Z3 executable")
parser.add_argument("--lean-only", action="store_true")
args = parser.parse_args()

def tool(requested, local, name):
    path = requested or (str(local) if local.is_file() else shutil.which(name))
    if not path:
        raise FileNotFoundError(f"Cannot find {name}. Use --{name} or add it to PATH.")
    return path

def run(argv, env=None):
    p = subprocess.run(argv, cwd=ROOT, capture_output=True, encoding="utf-8",
                       errors="replace", env=env)
    log = (p.stdout + p.stderr).strip()
    if p.returncode:
        raise RuntimeError(f"{argv[0]} failed with status {p.returncode}\n{log}")
    return log

def save(name, log):
    (ROOT/name).write_text(log+"\n", encoding="utf-8")
    print(log, flush=True)

lean = tool(args.lean, TEMP/"lean-4.25.2-windows"/"bin"/"lean.exe", "lean")
source = (ROOT/"Main.lean").read_text(encoding="utf-8")
if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", source):
    raise RuntimeError("Unexpected declaration or proof escape in Main.lean")
version = run([lean, "--version"])
out = run([lean, "-DwarningAsError=true", "Main.lean"])
for target in ("theorem1","Routine.main"):
    line = f"'ConstrainedForest.Instance.{target}' depends on axioms: "
    match = [r for r in out.splitlines() if r.startswith(line)]
    if len(match)!=1 or set(match[0][len(line):].strip("[]").split(", "))!={
        "propext","Classical.choice","Quot.sound"}:
        raise RuntimeError(f"Unexpected axiom report for {target}\n{out}")
save("lean.log",version+"\nlean -DwarningAsError=true Main.lean\n"+out+
     "\nExit status 0. All implementation premises remain explicit theorem parameters.")
if args.lean_only:
    sys.exit(0)

env = os.environ.copy()
lib = TEMP/"formal_lib"
if lib.is_dir():
    env["PYTHONPATH"] = str(lib)+os.pathsep+env.get("PYTHONPATH","")
z3 = tool(args.z3, lib/"bin"/"z3.exe", "z3")
save("checks.log",run([sys.executable, "-B", "check_arithmetic.py", "--dump", "smt"],env))
files = sorted((ROOT/"smt").glob("*.smt2"))
if len(files)!=16:
    raise RuntimeError(f"Expected 16 standalone queries, found {len(files)}")
lines=[run([z3,"-version"])]
for f in files:
    result=run([z3,"-smt2",str(f)])
    if result!="unsat":
        raise RuntimeError(f"{f.name}: {result}")
    lines.append(f"{f.name} {result}")
save("replay.log","\n".join(lines))

