#!/usr/bin/env python3
"""Check the graph paper and its plane construction in one Lean 4.35.0 environment."""

import argparse
import hashlib
import os
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAPER_A = runpy.run_path(str(HERE.parent / "A/verify.py"))
sha = PAPER_A["sha"]
imports = PAPER_A["IMPORTS"].findall
object_hash = PAPER_A["object_hash"]


def graphs(out, vendor, built):
    lib, logs = out / "lib", out / "logs"
    search = [str(lib)]
    if built:
        search.append(str(built))
    search.extend(PAPER_A["mathlib_search"]())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(search), LEAN_NUM_THREADS="2")
    manifest = {}
    for line in (out / "sources.sha256").read_text().splitlines():
        digest, path = line.split("  ", 1)
        manifest[path] = digest
    done = {}
    visiting = set()

    def compile_file(base, rel, name, target=None):
        cmd = [*PAPER_A["LEAN"], "-DwarningAsError=true"]
        if target:
            target.parent.mkdir(exist_ok=True, parents=True)
            cmd.extend(["-o", str(target)])
        print(name, flush=True)
        log = logs / f"{name}.log"
        with log.open("w") as stream:
            result = subprocess.run(cmd + [str(rel)], cwd=base, env=env,
                                    stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(f"Lean failed. See {log}")
        return log

    def visit(name):
        if not name.startswith("ATG."):
            return ""
        if name in done:
            return done[name]
        if name in visiting:
            raise SystemExit(f"Import cycle through {name}")
        visiting.add(name)
        rel = Path(*name.split(".")).with_suffix(".lean")
        target = lib / rel.with_suffix(".olean")
        stamp = target.with_suffix(".fingerprint")
        if name.startswith(("ATG.A.", "ATG.Foundations.")):
            # The preceding check of A has already validated its full import closure.
            if not any(str(prefix / rel) in manifest for prefix in (Path("."), Path("checks/A"))):
                raise SystemExit(f"Missing input from paper A: {name}")
            key, digest = stamp.read_text().splitlines()
            if object_hash(target) != digest:
                raise SystemExit(f"Changed object from paper A: {name}")
        else:
            base = ROOT if (ROOT / rel).is_file() else HERE
            src = base / rel
            path = str(src.relative_to(ROOT))
            manifest[path] = sha(src)
            dependencies = [visit(dep) for dep in imports(src.read_text())]
            key = hashlib.sha256("".join([manifest[path], *dependencies]).encode()).hexdigest()
            if not (target.is_file() and stamp.is_file()
                    and stamp.read_text() == key + "\n" + object_hash(target)):
                stamp.unlink(missing_ok=True)
                compile_file(base, rel, name, target)
                stamp.write_text(key + "\n" + object_hash(target))
        visiting.remove(name)
        done[name] = key
        return key

    for audit in ("Laws.lean", "Placed.lean"):
        src = HERE / audit
        manifest[str(src.relative_to(ROOT))] = sha(src)
        for name in imports(src.read_text()):
            visit(name)
        log = compile_file(HERE, Path(audit), audit)
        PAPER_A["verify_report"](src, log)
    for path, digest in manifest.items():
        source = vendor / path[7:] if path.startswith("vendor/") else ROOT / path
        if sha(source) != digest:
            raise SystemExit(f"Input changed during the check: {path}")
    (out / "graphs.sha256").write_text("".join(
        f"{digest}  {path}\n" for path, digest in sorted(manifest.items())))
    print("Graph proofs and placement checks complete.")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--vendor", required=True, type=Path)
    parser.add_argument("--built", type=Path)
    parser.add_argument("--cache-sha256")
    args = parser.parse_args()
    # Accept exactly the arguments above. The checker for A must run all three audits.
    PAPER_A["main"]()
    graphs(args.output.resolve(), args.vendor.resolve(), args.built.resolve() if args.built else None)


if __name__ == "__main__":
    main()
