#!/usr/bin/env python3
"""Build Paper A and check its proof terms with Lean 4.35.0."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
from pathlib import Path
import re
import runpy
import subprocess

MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
AUDITS = {"core": "Core.lean", "placements": "Placements.lean", "final": "Final.lean"}
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = ["lean", "+leanprover/lean4:v4.35.0", "-j2", "-DautoImplicit=false"]
SOURCES = {"OAI": "oai", "Lemmata": "lemmata", "FixedPointTheorems": "fixed-point-theorems"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORTS = re.compile(r"^[ \t]*(?:(?:public|private|meta|all)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)", re.M)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_report(source, log):
    names = re.findall(r"^#print axioms (\S+)", source.read_text(), re.M)
    if not names or len(names) != len(set(names)):
        raise SystemExit(f"Missing or duplicate declarations in {source}")
    for cmd in ("#check", "#print"):
        listed = re.findall(rf"^{cmd} (\S+)$", source.read_text(), re.M)
        if listed != names:
            raise SystemExit(f"Missing {cmd} in {source}")
    report = log.read_text()
    if "<not imported>" in report:
        raise SystemExit(f"Inaccessible proof in {log}")
    reports = re.findall(
        r"^'(\S+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        report, re.M)
    if sorted(name for name, _ in reports) != sorted(names):
        raise SystemExit(f"Axiom reports differ from the requested list in {source}")
    for name, axioms in reports:
        extra = set(re.findall(r"[^,\s]+", axioms)) - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms for {name}: {extra}")
    print(f"{source.name} checked {len(names)} declarations.", flush=True)


def mathlib_search():
    paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    mathlib = [p for p in paths if (p / "Mathlib").is_dir()]
    if len(mathlib) != 1:
        raise SystemExit("Use the LEAN_PATH from the pinned mathlib checkout.")
    package = mathlib[0].parents[3]
    # Both a detached Git HEAD and the revision in a Lake manifest are
    # immutable identifiers. Use the checkout here, independent of the host.
    githead = package / ".git" / "HEAD"
    if not githead.is_file() or githead.read_text().strip() != MATHLIB:
        raise SystemExit(f"Expected the detached mathlib revision {MATHLIB} at {package}")
    for path in paths:
        for root in (*SOURCES, "ATG", "TrianglePrices"):
            if (path / root).exists():
                raise SystemExit(f"Unexpected {root} in LEAN_PATH at {path}")
    return [str(p) for p in paths]


def vendor_hashes(vendor):
    hashes = {}
    for line in (HERE / "vendor.sha256").read_text().splitlines():
        digest, rel = line.split("  ", 1)
        source = vendor / rel
        if sha(source) != digest:
            raise SystemExit(f"Wrong source digest for {source}")
        hashes[source] = digest
    return hashes


def checked_objects(vendor, hashes, objects, pin):
    checker = vendor / "cache.py"
    if checker not in hashes or sha(checker) != hashes[checker]:
        raise SystemExit("The shared cache checker must match the pinned vendor tree.")
    if not re.fullmatch(r"[0-9a-f]{64}", pin):
        raise SystemExit("Expected a lowercase SHA-256 digest of the cache manifest.")
    os.environ["ELAN_TOOLCHAIN"] = LEAN[1][1:]
    verify = runpy.run_path(str(checker))["verify"]
    return verify(objects, pin)


def object_hash(target):
    files = [target] + [target.with_suffix(ext) for ext in
                        (".olean.private", ".olean.server", ".ir", ".ir.sig")]
    return hashlib.sha256(json.dumps(
        [(p.name, sha(p)) for p in files if p.is_file()]).encode()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="isolated build directory")
    parser.add_argument("--vendor", required=True, type=Path,
                        help="root of the three pinned upstream source trees")
    parser.add_argument("--built", type=Path, help="trusted local upstream cache")
    parser.add_argument("--cache-sha256", help="independent digest of .vendor-cache.json")
    parser.add_argument("--check-cache", action="store_true",
                        help="check cache integrity and import coverage without compiling")
    parser.add_argument("--only", choices=list(AUDITS),
                        help="partial check of one group of declarations")
    args = parser.parse_args()
    if not args.check_cache and not args.output:
        parser.error("--output is required when building")
    if bool(args.built) != bool(args.cache_sha256):
        parser.error("use --built and --cache-sha256 together")
    if args.check_cache and not args.built:
        parser.error("--check-cache requires --built and --cache-sha256")
    sys.setrecursionlimit(20000)
    vendor = args.vendor.resolve()
    hashes = vendor_hashes(vendor)
    base_paths = mathlib_search()
    objects = args.built.resolve() if args.built else None
    reusable = None
    if objects:
        reusable = checked_objects(vendor, hashes, objects, args.cache_sha256)
        for name in ("ATG", "TrianglePrices"):
            if (objects / name).exists():
                raise SystemExit(f"Unexpected {name} in the shared cache")
    search = []
    if not args.check_cache:
        out = args.output.resolve()
        if objects and (objects == out or objects in out.parents or out in objects.parents):
            raise SystemExit("Keep the shared cache and build output in separate directories.")
        lib, logs = out / "lib", out / "logs"
        mode = out / "environment.txt"
        identity = "\n".join([" ".join(LEAN), MATHLIB, sha(HERE / "vendor.sha256"),
                              args.cache_sha256 or "source -j1"])
        if mode.is_file() and mode.read_text() != identity:
            raise SystemExit("Choose a fresh output directory when changing dependencies.")
        if not mode.is_file() and out.is_dir() and any(out.iterdir()):
            raise SystemExit("Use an empty directory for the first check.")
        if objects and any((lib / name).exists() for name in SOURCES):
            raise SystemExit("Local objects would shadow the shared cache.")
        for d in (lib, logs):
            d.mkdir(parents=True, exist_ok=True)
        mode.write_text(identity)
        search.append(str(lib))
    if objects:
        search.append(str(objects))
    search.extend(base_paths)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(search), LEAN_NUM_THREADS="2")
    lookup = {}
    manifest = {}
    inputs = {}
    visiting = set()
    upstream = set()
    compiled = set()

    def resolve(module):
        rel = Path(*module.split(".")).with_suffix(".lean")
        family = module.split(".")[0]
        if family in SOURCES:
            base = vendor / SOURCES[family]
        elif family in {"ATG", "TrianglePrices"}:
            base = ROOT if (ROOT / rel).is_file() else HERE
        else:
            return None
        return base, rel

    def compile_file(base, source, name, target=None):
        if args.check_cache or (objects and base not in (ROOT, HERE)):
            raise SystemExit("Unexpected compilation in cache mode")
        compiled.add(name)
        command = LEAN.copy()
        if base in (ROOT, HERE):
            command.append("-DwarningAsError=true")
        else:
            command[2] = "-j1"
        if target is not None:
            target.parent.mkdir(parents=True, exist_ok=True)
            command += ["-o", str(target)]
        command.append(str(source))
        print(name, flush=True)
        log = logs / f"{name}.log"
        with log.open("w") as stream:
            result = subprocess.run(command, cwd=base, env=env,
                                    stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(f"Lean failed. See {log}")
        return log

    def visit(module):
        if module in lookup:
            return lookup[module]
        pair = resolve(module)
        if pair is None:
            return ""
        if module in visiting:
            raise SystemExit(f"Dependency cycle through {module}")
        visiting.add(module)
        base, rel = pair
        src = base / rel
        digest = sha(src)
        if base in (ROOT, HERE):
            label = src.relative_to(ROOT)
        else:
            upstream.add(module)
            if hashes.get(src) != digest:
                raise SystemExit(f"Upstream source absent from vendor.sha256: {src}")
            label = Path("vendor") / src.relative_to(vendor)
        inputs[src] = digest
        manifest[str(label)] = digest
        dependencies = [visit(x) for x in IMPORTS.findall(src.read_text())]
        external = module in upstream
        if external and objects:
            if module not in reusable:
                raise SystemExit(f"Missing upstream module in the checked cache: {module}")
            dependencies.append(reusable[module])
        key = hashlib.sha256(json.dumps([module, digest, dependencies]).encode()).hexdigest()
        if not args.check_cache and not (external and objects):
            target = (lib / rel).with_suffix(".olean")
            stamp = target.with_suffix(".fingerprint")
            if not (target.is_file() and stamp.is_file()
                    and stamp.read_text() == key + "\n" + object_hash(target)):
                stamp.unlink(missing_ok=True)
                compile_file(base, rel, module, target)
                stamp.write_text(key + "\n" + object_hash(target))
        visiting.remove(module)
        lookup[module] = key
        return key

    entries = [AUDITS[args.only]] if args.only else AUDITS.values()
    for audit in entries:
        src = HERE / audit
        for module in IMPORTS.findall(src.read_text()):
            visit(module)
        manifest[str(src.relative_to(ROOT))] = inputs[src] = sha(src)
        if not args.check_cache:
            report = compile_file(HERE, Path(audit), audit)
            verify_report(src, report)
    for path, digest in inputs.items():
        if sha(path) != digest:
            raise SystemExit(f"Input changed during the check: {path}")
    print(f"Upstream modules: {len(upstream)} needed, {len(compiled & upstream)} compiled.")
    if args.check_cache:
        print("Cache and import coverage checked. No proof audit requested.")
        return
    name = f"{args.only}.sha256" if args.only else "sources.sha256"
    (out / name).write_text("".join(
        f"{h}  {n}\n" for n, h in sorted(manifest.items())))


if __name__ == "__main__":
    main()
