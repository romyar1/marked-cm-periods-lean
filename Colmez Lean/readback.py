#!/usr/bin/env python3
"""Validate publication sources and historical evidence. This command does not run Lean."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
from prepare_upstream import ROOT, SHARED, DIGEST, REV, digest, graph, module_source, upstream_targets
import proof_audit as proof


def check(ok, what):
    if not ok:
        raise ValueError(what)


def load(path):
    return json.loads(path.read_text())


def axiom_check(sizes, theorems, policy):
    check(set(policy) == {"propext", "Classical.choice", "Quot.sound"}, "axiom policy changed")
    for m, names in theorems.items():
        check(m in sizes and len(names) <= sizes[m], "incorrect theorem count in " + m)
        for name, axioms in names.items():
            check(set(axioms) <= set(policy), "unexpected axiom at " + name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", type=Path, help="optional local copy of colmez.tex")
    parser.add_argument("--rebuilt", type=Path, help="fresh arithmetic receipt from verify.py")
    args = parser.parse_args()
    folder = ROOT / "audit"
    core = load(folder / "core.json")
    report = load(folder / "publication.json")
    guide = load(proof.GUIDE)
    deps = graph("ColmezArithmetic")
    sources = {m: digest(Path(*module_source(m))) for m in deps}
    check(sources == report["publication_source_sha256"], "source or import graph changed")
    for base, subdir in [(ROOT, "Colmez"), (ROOT, "ColmezArithmetic"), (SHARED, "SharedLean")]:
        for path in (base / subdir).rglob("*.lean"):
            check(".".join(path.relative_to(base).with_suffix("").parts) in deps, "unreachable file " + str(path))
    selected = report["original_sources_sha256"]
    trimmed = set(report["original_source_sha256_for_trimmed_files"])
    check(set(selected) == set(sources) - trimmed, "historical source scope changed")
    check(set(selected) == set(report["original_constants_checked"]), "coverage changed")
    check(all(sources[m] == h for m, h in selected.items()), "source differs from prior build")
    check(all(selected[m] == h for m, h in report["checked_reuse_source_sha256"].items()),
          "historical reuse evidence changed")
    check(report["compiler"].startswith("Lean (version 4.36.0,"), "unexpected arithmetic compiler")
    check(report["git_pins"]["mathlib"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "Mathlib pin")
    check(report["axiom_math_revision"] == REV and report["archive_sha256"] == DIGEST, "upstream pin")
    axiom_check(report["original_constants_checked"], report["original_theorem_dependencies"],
                report["allowed_axioms"])
    check(core["compiler"].startswith("Lean (version 4.33.1,"), "unexpected core compiler")
    check(set(graph("Colmez")) == set(core["sources_sha256"]) == set(core["constants_checked"]),
          "core modules changed")
    check(all(selected[m] == h for m, h in core["sources_sha256"].items()), "core differs from arithmetic")
    pins = {p["name"]: p["rev"] for p in load(ROOT / "lake-manifest.json")["packages"] if p["type"] == "git"}
    check(pins == core["git_pins"], "core package revisions changed")
    axiom_check(core["constants_checked"], core["theorem_dependencies"], core["allowed_axioms"])
    common = ["verify.py", "prepare_upstream.py", "checked_cache.py", "audit/Check.lean.in"]
    extra = ["compatibility.py", "audit/Reachability.lean.in", "audit/Guide.json"]
    for record, files in [(core, common + ["lake-manifest.json", "lean-toolchain"]), (report, common + extra)]:
        for file in files:
            check(digest(ROOT / file) == record["inputs_sha256"][Path(file).name], "changed input " + file)
    check(digest(Path(proof.__file__)) == report["selected_proof_audit_sha256"], "changed proof audit")
    if args.paper:
        proof.PAPER = args.paper.resolve()
        check(proof.PAPER.is_file(), "paper missing")
    if proof.PAPER.is_file():
        check(digest(proof.PAPER) == report["manuscript_sha256_at_start"], "draft hash mismatch")
    locations = defaultdict(set)
    for entry in report["manuscript"].values():
        for name, m in entry["declarations"].items():
            check(m in selected and report["original_constants_checked"][m] > 0, "unverified location " + name)
            locations[name].add(m)
    rows = proof.manuscript_guide(guide, locations)
    for label, entry in rows.items():
        original = report["manuscript"][label]
        check(entry["declarations"] == original["declarations"], "proof map differs at " + label)
        if entry["line"] is not None:
            check(entry["line"] == original["line"], "location changed at " + label)
    check(set(proof.INDEPENDENT + proof.OTHER) == set(report["proofs"]), "selected audit roots changed")
    for name, keys in proof.REQUIRED.items():
        check(set(keys) <= set(report["proofs"][name]["reached"]), "missing recorded dependency at " + name)
    print(f"{len(sources)} modules, {len(selected)} byte-identical to prior proof inputs, {len(trimmed)} scoped files")
    print(f"{len(rows)} draft labels, {len(locations)} names in unchanged modules, {len(report['proofs'])} historical proof records")
    print(f"{len(upstream_targets())} external build targets, {len(core['sources_sha256'])} optional core modules")
    if args.rebuilt:
        fresh = load(args.rebuilt)
        paths = load(args.rebuilt.with_suffix(".paths.json"))
        check(fresh["root"] == "ColmezArithmetic" and fresh["compiler"].startswith("Lean (version 4.36.0,"),
              "incorrect fresh build")
        check(fresh["sources_sha256"] == sources and set(fresh["constants_checked"]) == set(sources),
              "fresh source coverage changed")
        for key in ["git_pins", "axiom_math_revision", "archive_sha256"]:
            check(fresh[key] == report[key], "fresh build pin mismatch " + key)
        for file in common + extra + ["proof_audit.py"]:
            check(digest(ROOT / file) == fresh["inputs_sha256"][Path(file).name], "fresh input mismatch " + file)
        axiom_check(fresh["constants_checked"], fresh["theorem_dependencies"], fresh["allowed_axioms"])
        check(paths["receipt_sha256"] == digest(args.rebuilt), "fresh trace and receipt differ")
        check(paths["modules"] == len(sources) and paths["total_declarations"] == sum(fresh["constants_checked"].values()),
              "fresh module or declaration count mismatch")
        check(set(paths["roots"]) == set(report["proofs"]), "fresh proof roots changed")
        check(set(paths["manuscript"]) == set(guide), "fresh draft labels changed")
        for label, entry in paths["manuscript"].items():
            check(entry["declarations"] == rows[label]["declarations"], "fresh proof map differs at " + label)
        print("Fresh arithmetic receipt and proof map match this release.")
    else:
        print("Historical evidence and source integrity only. Run verify.py to check this selection with Lean.")


if __name__ == "__main__":
    main()
