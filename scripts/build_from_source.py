#!/usr/bin/env python3
"""Compile every local module of this repository from source, in dependency order.

Usage: build_from_source.py REPO_DIR BUILD_DIR [ROOT_MODULE ...]

Only .lean sources are read; no project .olean is reused. Mathlib and its
dependencies are taken from an existing package cache (env MATHLIB_PACKAGES,
default REPO_DIR/.lake/packages) built at the Mathlib revision pinned in
lakefile.toml. The Lean binary is env LEAN, default `lean` on PATH. `lake build` gives the same result for normal users;
this script exists so that a shared machine can replay without network access.
"""
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

repo = Path(sys.argv[1]).resolve()
build = Path(sys.argv[2]).resolve()
roots = sys.argv[3:] or ["G1", "Erdos168"]
lean = Path(os.environ.get("LEAN") or shutil.which("lean") or "lean")
cache = Path(os.environ.get("MATHLIB_PACKAGES", str(repo / ".lake" / "packages")))
local_prefixes = ("G1", "Erdos168")
build.mkdir(parents=True, exist_ok=False)


def src(mod):
    return repo / (mod.replace(".", "/") + ".lean")


def imports(mod):
    out = []
    for line in src(mod).read_text().splitlines():
        m = re.match(r"\s*import\s+(\S+)", line)
        if m and m.group(1).split(".")[0] in local_prefixes:
            out.append(m.group(1))
    return out


order, seen = [], set()


def visit(mod, stack=()):
    if mod in seen:
        return
    if mod in stack:
        raise SystemExit(f"import cycle at {mod}")
    for dep in imports(mod):
        visit(dep, stack + (mod,))
    seen.add(mod)
    order.append(mod)


for r in roots:
    visit(r)

env = dict(os.environ)
env["LEAN_PATH"] = ":".join([str(build)] + [
    str(p / ".lake/build/lib/lean") for p in sorted(cache.iterdir())
    if (p / ".lake/build/lib/lean").is_dir()])
subprocess.run([str(lean), "--version"], check=True, env=env)
print(f"{len(order)} local modules", flush=True)
for i, mod in enumerate(order, 1):
    rel = Path(mod.replace(".", "/"))
    (build / rel).parent.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    res = subprocess.run(
        [str(lean), "-j", "1", "-DautoImplicit=false", f"--root={repo}",
         "-o", str(build / rel.with_suffix(".olean")),
         "-i", str(build / rel.with_suffix(".ilean")), str(src(mod))],
        env=env, capture_output=True, text=True)
    print(f"[{i}/{len(order)}] {mod} rc={res.returncode} {time.time()-t0:.1f}s", flush=True)
    if res.stdout.strip():
        print(res.stdout.rstrip(), flush=True)
    if res.returncode != 0:
        print(res.stderr, flush=True)
        raise SystemExit(res.returncode)
print("ALL OK", flush=True)
