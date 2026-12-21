"""Run the component tests described in Appendix C."""
from pathlib import Path
from argparse import ArgumentParser
import subprocess
import sys

if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument("--quick",action="store_true")
    args=cli.parse_args()
    if not __debug__:
        raise RuntimeError("Please run with assertions enabled")
    work=Path(__file__).resolve().parent
    groups=["scale_bounds","cf_oracle","premium","price_schedule","common_trees","joint_chords","regional_links","two_pass","switches","label_stairs"]
    if not args.quick:
        groups.extend(["physical","four","continuous"])
    for suffix in groups:
        name="verify_"+suffix+".py"
        opts=["--quick"] if args.quick and suffix!="scale_bounds" else []
        print("Checking",name,flush=True)
        subprocess.run([sys.executable,"-B",str(work/name),*opts],cwd=work,check=True)
    print("All selected checks completed.")

