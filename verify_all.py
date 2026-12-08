#!/usr/bin/env python3
"""Reproduce the finite calculations and the optional standalone Lean audit."""
import argparse
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
MIB = 1024 * 1024


def process_tree(pid):
    # macOS and Linux ps report resident memory in KiB.
    listing = subprocess.check_output(["ps", "-axo", "pid=,ppid=,rss="], text=True)
    children = {}
    sizes = {}
    for line in listing.splitlines():
        child, parent, rss = map(int, line.split())
        children.setdefault(parent, []).append(child)
        sizes[child] = rss
    tree = [pid]
    for ancestor in tree:
        tree.extend(children.get(ancestor, []))
    return tree, max(sizes.get(p, 0) for p in tree)


def run_limited(args, cwd, env, seconds=59):
    start = time.monotonic()
    proc = subprocess.Popen(args, cwd=cwd, env=env, start_new_session=True)
    tree = [proc.pid]
    try:
        while proc.poll() is None:
            tree, rss = process_tree(proc.pid)
            if rss > MIB:
                raise RuntimeError(f"{args[0]} exceeded 1,024 MiB RSS in one process")
            if time.monotonic() - start >= seconds:
                raise TimeoutError(f"{args[0]} exceeded {seconds} seconds")
            time.sleep(0.12)
    except BaseException:
        for pid in reversed(tree):
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        proc.wait()
        raise
    if proc.returncode:
        raise subprocess.CalledProcessError(proc.returncode, args)


def serial_environment():
    env = os.environ.copy()
    for name in ("LEAN_NUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS",
                 "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "RAYON_NUM_THREADS"):
        env[name] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    return env


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("fast", "full"), default="fast")
    mode = parser.parse_args().mode
    checks = ROOT / "verification"
    env = serial_environment()
    start = time.monotonic()
    for script in ("block_tables", "semantic_images", "geometry", "census", "fixing",
                   "signed", "templates", "sharpness"):
        run_limited([sys.executable, "-B", script + ".py"], checks, env)
    if mode == "full":
        with tempfile.TemporaryDirectory() as tmp:
            compiler = env.get("CXX") or shutil.which("clang++") or shutil.which("g++")
            if not compiler:
                sys.exit("Full mode requires a C++17 compiler.")
            binary = str(Path(tmp) / "cube")
            run_limited([compiler, "-std=c++17", "-O1", "-Wall", "-Wextra", "-Werror", "-pedantic",
                         "independent.cpp", "-o", binary], checks, env)
            run_limited([binary], checks, env)
        for phase in ("--build-only", "--replay-only"):
            run_limited(["./verify_lean.sh", phase], ROOT / "lean", env)
    print(f"PASS ({mode}, {time.monotonic() - start:.3f} seconds).")


if __name__ == "__main__":
    main()
