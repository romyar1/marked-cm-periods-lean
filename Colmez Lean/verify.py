#!/usr/bin/env python3
"""Recompile the selected import graph in isolation, then check axiom dependencies."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import json
import checked_cache
import proof_audit
import os
from pathlib import Path
import subprocess as sp
import tempfile
from prepare_upstream import ROOT, REV, DIGEST, digest, git_pins, verify_archive

from prepare_upstream import SHARED, graph, module_source

PAPER = ROOT.parent / "Publication drafts" / "Marked CM periods" / "colmez.tex"
CHECK = ROOT / "audit/Check.lean.in"
FLAGS = ["-DwarningAsError=true", "-DautoImplicit=false"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="include arithmetic using prepared Axiom Math tree")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--receipt", type=Path, help="write a JSON receipt only on success")
    parser.add_argument("--reuse-checked", type=Path, help="reuse an explicitly trusted verification cache")
    parser.add_argument("--export-checked", type=Path, help="save checked artifacts in a new directory")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    clean = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH"}}
    top = "ColmezArithmetic" if args.upstream else "Colmez"
    upstream = args.upstream.resolve() if args.upstream else ROOT
    if args.upstream:
        verify_archive(upstream)
    pins = git_pins(upstream)
    def output(*cmd):
        return sp.check_output(cmd, cwd=upstream, env=clean, text=True).strip()
    lean = output("elan", "which", "lean")
    version = output(lean, "--version")
    expected = "4.36.0" if args.upstream else "4.33.1"
    if not version.startswith("Lean (version " + expected + ","):
        raise ValueError(version)
    paths = [(upstream / p).resolve() for p in output("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep) if p]
    paths = [p for p in paths if all(p != base / ".lake/build/lib/lean" for base in (ROOT, SHARED))]
    deps = graph(top)
    def sources():
        return {m: digest(Path(*module_source(m))) for m in deps}
    hashes = sources()
    extras = [ROOT / "checked_cache.py"]
    if args.upstream:
        import compatibility
        paths.insert(0, compatibility.build(upstream, lean, paths, args.jobs))
        overlay = upstream / ".lake/colmez-compat"
        extras += [ROOT / "compatibility.py", ROOT / "proof_audit.py", proof_audit.TEMPLATE, ROOT / "audit/Guide.json",
                   overlay / "sources.json", overlay / "modules.json"]
        overlay_snapshot = compatibility.verify_overlay(upstream)
        overlay_sources = overlay_snapshot["sources"]
    def checks():
        return {f.name: digest(f) for f in (CHECK, ROOT / "verify.py", ROOT / "prepare_upstream.py",
                upstream / "lake-manifest.json", upstream / "lean-toolchain", *extras)}
    inputs = checks()
    paper = digest(PAPER) if PAPER.is_file() else None
    with tempfile.TemporaryDirectory(prefix="colmez-verify-") as tmp:
        env = dict(clean, LEAN_PATH=os.pathsep.join(map(str, [tmp, *paths])), LEAN_NUM_THREADS="2")
        def build(m):
            base, src = module_source(m)
            obj = Path(tmp) / src.with_suffix(".olean")
            obj.parent.mkdir(exist_ok=True, parents=True)
            sp.run([lean, *FLAGS, "-o", obj, src], cwd=base, env=env, check=True)
            print(f"Checked {m}", flush=True)
        done, running = set(), {}
        if args.reuse_checked:
            done, reuse = checked_cache.reuse(args.reuse_checked, tmp, deps, hashes, inputs,
                                              top, version, pins, overlay_snapshot if args.upstream else None)
            print(f"Reused {len(done)} checked modules with unchanged dependencies.", flush=True)
        with ThreadPoolExecutor(args.jobs) as pool:
            while len(done) < len(deps):
                for m in sorted(deps):
                    if m not in done and m not in running.values() and deps[m] <= done:
                        running[pool.submit(build, m)] = m
                if not running:
                    raise ValueError("cyclic imports")
                for future in wait(running, return_when=FIRST_COMPLETED).done:
                    future.result()
                    done.add(running.pop(future))
        test = Path(tmp) / "Check.lean"
        test.write_text(f"import {top}\n" + CHECK.read_text())
        result = sp.run([lean, *FLAGS, test], cwd=tmp, env=env, text=True, stdout=sp.PIPE)
        if result.returncode:
            print(result.stdout)
            result.check_returncode()
        sizes, theorems = {}, {}
        for line in result.stdout.splitlines():
            if line.startswith("MODULE "):
                _, m, size = line.split()
                sizes[m] = int(size)
            elif line.startswith("THM "):
                _, m, name, axioms = line.split(" ", 3)
                theorems.setdefault(m, {})[name] = sorted(a.strip() for a in axioms[1:-1].split(",") if a.strip())
            else:
                raise ValueError(line)
        if sizes.keys() != deps.keys():
            raise ValueError(f"module audit mismatch: {sorted(sizes.keys() ^ deps.keys())}")
        report = dict(root=top, compiler=version, git_pins=pins, inputs_sha256=inputs,
                      manuscript_sha256_at_start=paper,
                      sources_sha256=hashes, constants_checked=sizes, theorem_dependencies=theorems,
                      allowed_axioms=["propext", "Classical.choice", "Quot.sound"])
        if args.reuse_checked:
            report.update(reuse=reuse)
        if args.upstream:
            report.update(axiom_math_revision=REV, archive_sha256=DIGEST,
                          tau_ceti_overlay_sha256=overlay_sources,
                          overlay_artifact_stamps=overlay_snapshot["modules"],
                          overlay_linked_stamps=overlay_snapshot["originals"],
                          overlay_signature_sha256=overlay_snapshot["signatures"],
                          renamed_families=compatibility.FAMILIES)
        # Build the two reports privately. Publish only after all checks pass.
        staged = Path(tmp) / "verified.json"
        staged.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        if args.upstream:
            proof_audit.audit(lean, FLAGS, tmp, env, top, sizes, staged)
            if compatibility.verify_overlay(upstream) != overlay_snapshot:
                raise ValueError("compatibility overlay changed during verification")
            verify_archive(upstream)
        if git_pins(upstream) != pins:
            raise ValueError("dependency source changes during verification")
        changed = sorted(m for m, h in sources().items() if hashes[m] != h)
        if changed or checks() != inputs or graph(top) != deps:
            raise ValueError(f"source, tool or import changes during verification: {changed}")
        if (digest(PAPER) if PAPER.is_file() else None) != paper:
            raise ValueError("the manuscript changed during verification")
        if args.export_checked:
            checked_cache.export(args.export_checked, tmp, hashes, staged)
        def publish(path, data):
            with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as fh:
                fh.write(data)
            Path(fh.name).replace(path)
        if args.receipt:
            if args.upstream:
                publish(args.receipt.with_suffix(".paths.json"), staged.with_suffix(".paths.json").read_bytes())
            publish(args.receipt, staged.read_bytes())
        print(f"Passed {len(sizes)} modules, {sum(sizes.values())} constants including generated declarations.")
        print("All axiom dependencies are within propext, Classical.choice, Quot.sound.")


if __name__ == "__main__":
    main()
