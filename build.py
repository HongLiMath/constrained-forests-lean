"""Rebuild the constrained-forest proofs with Lean 4.25.2 and Python 3.9+.

Run python build.py for a fresh build and an independent replay of the
saved proof terms. Only the Lean distribution is required. The solver
and geometry hypotheses are visible in the printed theorem statements.

To check a smaller set of modules without the extra term replay, use
--target followed by module names. ConstrainedForests checks the cost
bound, ApproximationTheorem adds the time analysis and the fractional
guarantee, and RoundingAssertion gives the rounding-or-separation result.
GraphGuarantee restates the main result using walks and explicit arrays.
"""
import argparse
import concurrent.futures as futures
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ROOTS = {
    "ApproximationTheorem": ("ConstrainedForest.theorem1", "ConstrainedForest.fractional"),
    "RoundingAssertion": ("ConstrainedForest.roundingAssertion",),
    "GraphGuarantee": ("ConstrainedForest.graphGuarantee",),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORTS = re.compile(r"^import[ \t]+([\w.]+)[ \t]*$", re.M)
BANNED = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|unsafe|opaque|native_decide|implemented_by|"
    r"extern|run_tac|run_cmd|skipKernelTC|ofReduceBool)\b"
)


def read(name):
    return (ROOT / (name + ".lean")).read_text(encoding="utf-8")


def dependencies(source, roots):
    # The import graph is deep enough to make recursive DFS undesirable.
    needed = {}
    active = set()
    stack = [(n, None) for n in reversed(roots)]
    while stack:
        name, deps = stack.pop()
        if deps is not None:
            active.remove(name)
            needed[name] = deps
            continue
        if name in needed:
            continue
        if name in active:
            raise ValueError(f"Cycle involving {name}")
        if name not in source:
            raise ValueError(f"Missing module {name}")
        active.add(name)
        deps = {d for d in IMPORTS.findall(source[name])
                if d.split(".")[0] not in {"Init", "Lean", "Std"}}
        stack.append((name, deps))
        stack.extend((d, None) for d in sorted(deps, reverse=True))
    return needed


def fingerprint(source, names):
    # A first-pass diagnostic only. The term audit uses the kernel environment.
    digest = hashlib.sha256()
    for name in sorted(names):
        text = source[name]
        code = re.sub(r"(?s)/-.*?-/|(?m:--[^\n]*)", " ", text)
        match = BANNED.search(code)
        if match:
            raise ValueError(f"{name}.lean: review token {match[0]}")
        digest.update((name + ".lean\0" + text + "\0").encode("utf-8"))
    return digest.hexdigest()


def check_reports(name, log):
    reports = re.findall(r"'([^\n]+?)' depends on axioms:\s*\[([^\]]*)\]", log)
    for decl, raw in reports:
        extra = {a.strip() for a in raw.split(",") if a.strip()} - ALLOWED
        if extra:
            raise RuntimeError(f"{decl} uses unexpected axioms {sorted(extra)}")
    for root in ROOTS.get(name, ()):
        if not any(decl == root for decl, _ in reports):
            raise RuntimeError(f"Missing axiom report for {root}\n{log}")


def build(needed, jobs, check, emit):
    done = set()
    running = {}
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done) < len(needed):
            ready = sorted(n for n, ds in needed.items()
                           if n not in done and n not in running.values() and ds <= done)
            for name in ready[:jobs-len(running)]:
                running[pool.submit(check, name)] = name
            if not running:
                raise RuntimeError("No module is ready")
            finished, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
            for job in finished:
                name = running.pop(job)
                log = job.result()
                done.add(name)
                emit(f"PASS {name}.lean")
                if log:
                    emit(log)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="path to lean 4.25.2")
    parser.add_argument("--core-lib", type=Path,
                        help="optional directory of distribution libraries for split installations")
    parser.add_argument("--jobs", type=int, default=2, help="simultaneous Lean processes")
    parser.add_argument("--target", nargs="+", help="selected modules and dependencies only")
    parser.add_argument("--log", type=Path, help="file for the successful build report")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    exe = shutil.which(args.lean or "lean")
    if not exe:
        parser.error("provide Lean 4.25.2 via PATH or --lean")
    lean = str(Path(exe).absolute())
    source = {p.stem: read(p.stem) for p in ROOT.glob("*.lean")}
    if not source:
        parser.error("no Lean modules in the source directory")
    if args.log and args.log.resolve() in {p.resolve() for p in ROOT.glob("*") if p.suffix in {".lean", ".py"}}:
        parser.error("the log must be distinct from all source files")
    if not args.target:
        for name in (*ROOTS, "KernelAudit"):
            if name not in source:
                parser.error(f"missing required module {name}")
    needed = dependencies(source, args.target or sorted(source))
    digest = fingerprint(source, needed)
    lines = []

    def emit(text):
        lines.append(text)
        print(text, flush=True)

    emit(subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip())
    emit(f"Sources: {len(needed)} modules, SHA-256 {digest} (UTF-8, LF)")
    with tempfile.TemporaryDirectory(prefix="cf-oleans-") as tmp:
        scope = [tmp]
        if args.core_lib:
            scope.append(str(args.core_lib.resolve(strict=True)))
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(scope)}

        def invoke(*options):
            cmd = [lean, "-DwarningAsError=true", *options]
            p = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True,
                               encoding="utf-8", errors="replace")
            log = (p.stdout + p.stderr).strip()
            if p.returncode or any(x in log for x in ("sorryAx", "PANIC at", "uncaught exception:")):
                raise RuntimeError(f"Lean failed on {options[-1]} (exit {p.returncode})\n{log}")
            return log

        def check(name):
            if read(name) != source[name]:
                raise RuntimeError(f"{name}.lean changed during replay")
            log = invoke("-o", str(Path(tmp) / (name + ".olean")), name + ".lean")
            check_reports(name, log)
            return log

        build(needed, args.jobs, check, emit)
        if not args.target:
            log = invoke("-s", "65536", "--run", "KernelAudit.lean")
            for root in (r for group in ROOTS.values() for r in group):
                if f"Rechecked {root} with " not in log:
                    raise RuntimeError(f"No proof-term report for {root}\n{log}")
            if "Kernel replay succeeded" not in log:
                raise RuntimeError(f"Missing kernel replay result\n{log}")
            emit(log)
    if not args.target and set(source) != {p.stem for p in ROOT.glob("*.lean")}:
        raise RuntimeError("Module list changed during replay")
    for name in needed:
        if read(name) != source[name]:
            raise RuntimeError(f"{name}.lean changed during replay")
    emit(f"Checked {len(needed)} modules. The external hypotheses remain explicit theorem parameters.")
    if args.log:
        args.log.write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
