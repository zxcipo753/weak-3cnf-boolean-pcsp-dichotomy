#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${HOME}/.elan/bin:${PATH}"
export LEAN_NUM_THREADS=1
exec python3 - "$@" <<'PY'
import os
import re
import signal
import subprocess
import sys
import time
import tempfile
from pathlib import Path

root = Path.cwd()
mode = sys.argv[1:] or ["--all"]
if mode not in (["--all"], ["--build-only"], ["--replay-only"]):
    sys.exit("Usage: ./verify_lean.sh [--build-only | --replay-only]")
expected = "leanprover/lean4:v4.35.0"
if (root / "lean-toolchain").read_text().strip() != expected:
    sys.exit("Unexpected toolchain pin")
sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
version = subprocess.check_output([sysroot / "bin/lean", "--version"], text=True)
if "version 4.35.0," not in version:
    sys.exit(version)
files = sorted(Path("Paper1Lean").glob("*.lean")) + [Path("MainSpec.lean"), Path("AxiomAudit.lean")]
modules = {str(p.with_suffix("")).replace("/", "."): p for p in files}
declarations = set()
dag = {}
total_named = 0
for mod, path in modules.items():
    source = path.read_text()
    bad = re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|implemented_by|unsafe|ofReduceBool|ofReduceNat|trustCompiler)\b', source)
    if bad:
        sys.exit(f"{path}:{source[:bad.start()].count(chr(10))+1}: forbidden token {bad.group()}")
    imports = re.findall(r'^import\s+(\S+)', source, re.M)
    if any(i not in modules and i not in ("Std", "Init") for i in imports):
        sys.exit(f"Unexpected import in {path}")
    dag[mod] = [i for i in imports if i in modules]
    ns = re.search(r'^namespace\s+(\S+)', source, re.M)
    public = re.findall(r'^(?:@\[[^\n]*?\]\s*)?theorem\s+(\S+)', source, re.M)
    declarations.update((ns[1]+"." if ns else "")+n for n in public)
    total_named += len(public) + len(re.findall(r'^private theorem\s+', source, re.M))
order = []
def visit(mod):
    if mod not in order:
        for imp in dag[mod]:
            visit(imp)
        order.append(mod)
for mod in modules:
    visit(mod)
audit = (root / "AxiomAudit.lean").read_text()
printed = re.findall(r'^#print axioms\s+(\S+)$', audit, re.M)
if set(printed) != declarations or len(printed) != len(declarations):
    sys.exit(f"Audit inventory mismatch: {sorted(set(printed) ^ declarations)}")
required = {"Paper1Lean.weak3cnf_combinatorial_dichotomy",
            "Paper1Lean.folded_weak3cnf_combinatorial_dichotomy",
            "Paper1Lean.Census.single_relation_ternary_census", "Paper1Lean.Census.four_atom_census",
            "Paper1Lean.large_nand_certificates", "Paper1Lean.control_bit_sharpness",
            "Paper1Lean.negative_certificate", "Paper1Lean.fiveThree_sharpness"}
if not required <= declarations:
    sys.exit("Missing specification theorem")

peak_kib = 0

def run(args, timeout=55, env=None):
    global peak_kib
    start = time.monotonic()
    # Keep diagnostics off the pipe while observing Lake and its compiler child.
    with tempfile.TemporaryFile(mode="w+") as log:
        proc = subprocess.Popen(args, stdout=log, stderr=subprocess.STDOUT,
                                start_new_session=True, env=env)
        try:
            while proc.poll() is None:
                listing = subprocess.check_output(["ps", "-axo", "pgid=,rss="], text=True)
                rss = max((int(kib) for group, kib in (line.split() for line in listing.splitlines())
                           if int(group) == proc.pid), default=0)
                peak_kib = max(peak_kib, rss)
                if rss >= 1024 * 1024:
                    raise RuntimeError(f"RSS reached 1024 MiB: {args[-1]}")
                if time.monotonic() - start >= timeout:
                    raise TimeoutError(f"Command timed out: {args[-1]}")
                try:
                    proc.wait(timeout=0.08)
                except subprocess.TimeoutExpired:
                    pass
        except BaseException:
            if proc.poll() is None:
                os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            raise
        log.seek(0)
        out = log.read()
    if proc.returncode or re.search(r'(^|\n)(warning|error):', out):
        sys.exit(out or f"Command failed: {args}")
    return out

def inspect_audit(output):
    found = {}
    matches = re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
    allowed = {"propext","Classical.choice","Quot.sound"}
    for m in matches:
        axioms = {x.strip() for x in (m[2] or "").split(",") if x.strip()}
        if axioms - allowed:
            sys.exit(f"{m[1]}: unexpected axioms {axioms - allowed}")
        found[m[1]] = axioms
    if not declarations <= found.keys():
        sys.exit(f"Missing audit output for {sorted(declarations-found.keys())}")
    print(f"Axiom audit passed for all {len(declarations)} public theorems.")
    for name in sorted(required):
        print(name, sorted(found[name]))

if mode != ["--replay-only"]:
    run(["lake", "clean"])
    start = time.monotonic()
    audit_output = ""
    # One root at a time ensures Lake never launches independent compiler processes together.
    for mod in order:
        out = run(["lake", "build", "+"+mod])
        if mod == "AxiomAudit":
            audit_output = out
    run(["lake", "build"])
    seconds = time.monotonic() - start
    print(f"Clean serial Lake build: {seconds:.3f} s", flush=True)
    inspect_audit(audit_output)

if mode != ["--build-only"]:
    checker = sysroot / "bin/leanchecker"
    if not checker.is_file():
        sys.exit("Pinned toolchain has no leanchecker")
    env = os.environ.copy()
    env["PATH"] = str(sysroot / "bin") + os.pathsep + env["PATH"]
    env["LEAN_PATH"] = str(root / ".lake/build/lib/lean")
    start = time.monotonic()
    for mod in order:
        out = run([checker, "-v", mod], env=env)
        if "replaying "+mod+"\n" not in out:
            sys.exit(f"Missing replay confirmation for {mod}")
    print(f"leanchecker replayed {len(order)} modules in {time.monotonic()-start:.3f} s.")
print(f"Peak sampled process RSS: {peak_kib / 1024:.1f} MiB.")
print(f"{len(files)} modules, {sum(len(p.read_text().splitlines()) for p in files)} Lean lines, "
      f"{total_named} named theorems ({len(declarations)} public).")
PY
