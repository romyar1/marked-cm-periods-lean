#!/usr/bin/env python3
"""Check the import closure, resolve it with Lean, or recompile its Mathlib-only part."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

from prepare_upstream import ROOT, SHARED, URL, digest, git_pins, graph, module_source, verify_archive, IMPORT
from verify import FLAGS, CHECK

SNAPSHOT = ROOT / "audit/selection.json"
PUBLICATION = ROOT / "audit/publication.json"
REACHABILITY = ROOT / "audit/Reachability.lean.in"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compiler_identity(banner):
    match = re.fullmatch(r"Lean \(version ([^,]+), [^,]+, commit ([0-9a-f]{40}), Release\)", banner)
    require(match, f"Unexpected Lean release banner: {banner}")
    return match.groups()


def canonical(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def read_graph():
    record = json.loads(PUBLICATION.read_text())
    local = graph("ColmezArithmetic")
    imports = {}
    for module in local:
        src = Path(*module_source(module))
        require(digest(src) == record["publication_source_sha256"][module], f"Source differs in {module}")
        imports[module] = sorted(set(IMPORT.findall(src.read_text())))
    require(local.keys() == record["publication_source_sha256"].keys(), "Module set differs")
    return record, local, imports


def summarize(record, local, imports):
    changed = set(record["original_source_sha256_for_trimmed_files"])

    @lru_cache(None)
    def closure(module):
        return set.union({module}, *(closure(dep) for dep in local[module]))

    safe = {m for m in local if not closure(m) & changed}
    external = set.union(*(set(v) for v in imports.values())) - local.keys()
    math = {m for m in local if all(t.startswith("Mathlib.") or t == "Mathlib"
                                    for t in set(imports[m]) - local.keys())}
    focus = {m for m in math if closure(m) <= math}
    counts = {m: record["original_constants_checked"][m] for m in focus}
    dependencies = {m: v for m, v in record["original_theorem_dependencies"].items() if m in focus}
    rows = record["manuscript"]
    names = {n: m for row in rows.values() for n, m in row["declarations"].items()}
    altered = {label: sorted(n for n, m in row["declarations"].items() if m not in safe)
               for label, row in rows.items()}
    subset = {n: m for n, m in names.items() if m in focus}
    labels = [set(row["declarations"].values()) for row in rows.values()]
    index = (ROOT / "RESULTS.md").read_text()
    sections = re.split(r"^## `([^`]+)` at line (\d+)\n", index, flags=re.M)
    guide = json.loads((ROOT / "audit/Guide.json").read_text())
    require(sections[1::3] == list(guide), "Proof map order or labels differ")
    for label, number, text in zip(sections[1::3], sections[2::3], sections[3::3]):
        require(int(number) == rows[label]["line"], f"TeX location differs for {label}")
        require(guide[label]["note"] in text, f"Guide description differs for {label}")
        links = re.findall(r"^- \[`([^`]+)`\]\(([^)]+)\)", text, re.M)
        require([n for n, _ in links] == guide[label]["declarations"], f"Names differ for {label}")
        for name, link in links:
            module = names[name]
            expected = module.replace(".", "/") + ".lean"
            if module.startswith("SharedLean."):
                expected = "../Shared%20Lean/" + expected
            require(link == expected, f"Wrong source link for {name}")
    lower = closure(names["Colmez.marked_height_lower_bound"])
    result = {
        "publication_record_sha256": digest(PUBLICATION),
        "historical_modules": record["original_module_count"],
        "historical_traces_retained": len(record["proofs"]),
        "selected_modules": len(local), "identical_sources": len(record["original_sources_sha256"]),
        "identical_local_import_closures": len(safe), "lower_bound_local_closure": len(lower),
        "lower_bound_unchanged": lower <= safe, "direct_imports": sum(map(len, imports.values())),
        "direct_nonlocal_modules": len(external), "imports_sha256": canonical(imports),
        "labels": len(rows), "links": sum(len(v["declarations"]) for v in rows.values()),
        "distinct_names": len(names), "unchanged_local_closure_names": sum(m in safe for m in names.values()),
        "names_with_changed_local_imports": {k: v for k, v in altered.items() if v},
        "mathlib_subset": {"modules": len(focus), "names_in_map": len(subset),
                           "labels_touched": sum(bool(v & focus) for v in labels),
                           "complete_labels": sum(v <= focus for v in labels),
                           "module_names_sha256": canonical(sorted(focus)),
                           "historical_declarations": sum(counts.values()),
                           "historical_public_theorems": sum(map(len, dependencies.values())),
                           "historical_census_sha256": canonical([counts, dependencies])}}
    return result, focus, subset


def resolve(lean, upstream, imports, env):
    packages = upstream / ".lake/packages"
    roots = {"Colmez": ROOT, "ColmezArithmetic": ROOT, "SharedLean": SHARED,
             "Lib": upstream / "lean", "New": upstream / "lean", "Mathlib": packages / "mathlib",
             "TauCeti": packages / "TauCeti", "DedekindZetaZeroFree": packages / "dedekind_zeta"}
    search = os.pathsep.join(map(str, dict.fromkeys(roots.values())))
    init = (lean.parent.parent / "src/lean/Init.lean").resolve()
    for name, expected in sorted(imports.items()):
        lines = sp.check_output([lean, "--src-deps", Path(*module_source(name))], cwd=upstream,
                                env=dict(env, LEAN_SRC_PATH=search), text=True).splitlines()
        got = {Path(f).resolve(strict=True) for f in lines} - {init}
        wanted = {(roots[m.partition(".")[0]] / Path(*m.split(".")).with_suffix(".lean")).resolve(strict=True)
                  for m in expected}
        require(got == wanted, f"Lean resolved different imports for {name}")
    print(f"Lean resolved all imports for {len(imports)} modules. No declarations were elaborated by this step.")


def audit(lean, temp, env, local, focus, subset, expected):
    roots = sorted(focus - set.union(*(local[m] for m in focus)))
    program = temp / "Inspect.lean"
    program.write_text("".join(f"import {m}\n" for m in roots) + CHECK.read_text() + "\n" + REACHABILITY.read_text())
    lines = sp.check_output([lean, *FLAGS, program], cwd=temp, env=env, text=True).splitlines()
    counts, theorems, locations = {}, {}, set()
    for line in lines:
        if line.startswith("MODULE "):
            _, m, total = line.split()
            counts[m] = int(total)
        elif line.startswith("THM "):
            _, m, name, axioms = line.split(" ", 3)
            theorems.setdefault(m, {})[name] = sorted(a.strip() for a in axioms[1:-1].split(",") if a.strip())
        else:
            m, name, _, _ = json.loads(line)
            if name in subset:
                locations.add((name, m))
    require(locations == set(subset.items()), "Focused declaration locations differ")
    require(counts.keys() == focus, "Focused module set differs")
    require(canonical([counts, theorems]) == expected["historical_census_sha256"], "Focused census differs")
    print(f"Lean checked {len(counts)} modules and {sum(counts.values())} declarations, including "
          f"{len(locations)} names in the map. The full arithmetic proof requires verify.py.")


def compile_focus(lean, upstream, env, local, focus, subset, expected, workers):
    paths = sp.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=upstream, env=env, text=True)
    packages = (upstream / ".lake/packages").resolve()
    libs = [(upstream / p).resolve() for p in paths.strip().split(os.pathsep) if p]
    libs = [p for p in libs if packages in p.parents and p.relative_to(packages).parts[0] not in
            {"TauCeti", "dedekind_zeta"}]
    with tempfile.TemporaryDirectory(prefix="colmez-focus-") as directory:
        temp = Path(directory)
        check_env = dict(env, LEAN_PATH=os.pathsep.join(map(str, [temp, *libs])))

        def build(name):
            base, src = module_source(name)
            obj = temp / src.with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            sp.run([lean, *FLAGS, "-o", obj, src], check=True, cwd=base, env=check_env)

        done, pending, running = set(), set(focus), {}
        with ThreadPoolExecutor(workers) as pool:
            while pending or running:
                ready = sorted(m for m in pending if local[m] <= done)
                for m in ready[:workers - len(running)]:
                    pending.remove(m)
                    running[pool.submit(build, m)] = m
                require(bool(running), "Cyclic imports in focused graph")
                for task in wait(running, return_when=FIRST_COMPLETED).done:
                    task.result()
                    done.add(running.pop(task))
        audit(lean, temp, check_env, local, focus, subset, expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", type=Path)
    parser.add_argument("--upstream", type=Path, help="dedicated Lean 4.36.0 dependency directory")
    parser.add_argument("--prepare", action="store_true", help="create a new dependency directory without the full ERH build")
    parser.add_argument("--resolve", action="store_true", help="run lean --src-deps on the entire selection")
    parser.add_argument("--focus", action="store_true", help="recompile the Mathlib-only subgraph and audit it")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1 or (args.prepare or args.resolve or args.focus) and not args.upstream:
        parser.error("Use positive --jobs and pass --upstream for each Lean check or preparation.")
    paper = ["--paper", str(args.paper.resolve())] if args.paper else []
    sp.run([sys.executable, "-B", ROOT / "readback.py", *paper], check=True)
    record, local, imports = read_graph()
    result, focus, subset = summarize(record, local, imports)
    snapshot = json.loads(SNAPSHOT.read_text())
    require(snapshot["compiler"] == record["compiler"] and
            snapshot["manuscript_sha256"] == record["manuscript_sha256_at_start"], "Source identity differs")
    require(result == snapshot["source_comparison"], "Recorded comparison differs")
    checks = snapshot["fresh_checks"]
    require(checks["source_dependencies"] == {
        "command": "lean --src-deps", "modules": len(local), "direct_imports": result["direct_imports"],
        "mismatches": 0, "elaborates_declarations": False}, "Resolution summary differs")
    if "mathlib_subset" in checks:
        s = result["mathlib_subset"]
        require(checks["mathlib_subset"] == {
            "modules": len(focus), "declarations": s["historical_declarations"],
            "public_theorems": s["historical_public_theorems"], "mapped_names": len(subset),
            "labels_touched": s["labels_touched"], "complete_labels": s["complete_labels"],
            "allowed_axioms": record["allowed_axioms"], "census_sha256": s["historical_census_sha256"]},
            "Focused summary differs")
    if "arithmetic_graph" in checks:
        full = checks["arithmetic_graph"]
        require(full["total_modules"] == len(local) and full["proof_roots"] == len(record["proofs"]) and
                full["labels"] == result["labels"] and full["unique_mapped_names"] == result["distinct_names"] and
                full["tex_sha256"] == snapshot["manuscript_sha256"] and full["commit"] == snapshot["source_commit"],
                "Arithmetic summary differs")
    print(f"Validated the map and local import closures for {result['distinct_names']} distinct names.")
    if not (args.prepare or args.resolve or args.focus):
        return
    upstream = args.upstream.resolve()
    env = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH"}}
    env["LEAN_NUM_THREADS"] = "1"
    if args.prepare:
        require(ROOT not in upstream.parents and SHARED not in upstream.parents, "Use a separate build directory")
        upstream.mkdir(parents=True, exist_ok=False)
        sp.run(["curl", "-fsSL", "--retry", "3", URL, "-o", "source.tar.gz"], cwd=upstream, check=True)
    verify_archive(upstream, extract=args.prepare)
    pins = git_pins(upstream, prepare=args.prepare)
    require(pins == record["git_pins"], "Different upstream pins")
    lean = Path(sp.check_output(["elan", "which", "lean"], cwd=upstream, env=env, text=True).strip())
    # The historical receipt records a macOS target. Only the target may vary.
    version = sp.check_output([lean, "--version"], cwd=upstream, text=True).strip()
    require(compiler_identity(version) == compiler_identity(record["compiler"]),
            f"Use the arithmetic toolchain from the publication record, got {version}")
    if args.prepare and args.focus:
        sp.run(["lake", "exe", "cache", "get"], cwd=upstream, env=env, check=True)
    if args.resolve:
        resolve(lean, upstream, imports, env)
    if args.focus:
        compile_focus(lean, upstream, env, local, focus, subset, result["mathlib_subset"], args.jobs)
    verify_archive(upstream)
    require(git_pins(upstream) == pins and read_graph() == (record, local, imports), "Changed inputs during check")


if __name__ == "__main__":
    main()
