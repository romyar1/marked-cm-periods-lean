"""Optional reuse of explicitly trusted output from a previous isolated check.

The default verifier never consults this cache. Integrity checks detect
changes to the selected snapshot. The hashes are not signatures.
"""
import json
from pathlib import Path
import shutil

from prepare_upstream import digest


def target(directory, name):
    return Path(directory) / Path(*name.split(".")).with_suffix(".olean")


def reuse(directory, tmp, deps, hashes, inputs, top, compiler, pins, overlay=None):
    directory = directory.resolve()
    prior = directory / "receipt.json"
    report = json.loads(prior.read_bytes())
    if (report["root"] != top or report["git_pins"] != pins or report["compiler"] != compiler
            or set(report["allowed_axioms"]) != {"propext", "Classical.choice", "Quot.sound"}):
        raise ValueError("previous compiler, root, dependencies or axiom policy differ")
    for key in ["lake-manifest.json", "lean-toolchain", "modules.json", "sources.json"]:
        if report["inputs_sha256"].get(key) != inputs.get(key):
            raise ValueError("different upstream input: " + key)
    if overlay is not None:
        for key, field in [("overlay_linked_stamps", "originals"),
                           ("overlay_artifact_stamps", "modules"),
                           ("overlay_signature_sha256", "signatures")]:
            if key in report and report[key] != overlay[field]:
                raise ValueError("changed overlay input: " + key)
    artifacts = json.loads((directory / "oleans.json").read_bytes())
    previous = report["sources_sha256"]
    if (previous.keys() != report["constants_checked"].keys() or
            previous != json.loads((directory / "sources.json").read_bytes())):
        raise ValueError("incomplete verification snapshot")
    eligible = {m for m in deps if previous.get(m) == hashes[m] and m in artifacts and m != top}
    while True:
        removed = {m for m in eligible if not deps[m] <= eligible}
        if not removed:
            break
        eligible -= removed
    reused = {}
    for m in sorted(eligible):
        src = target(directory / "lib", m)
        dst = target(tmp, m)
        if not src.is_file() or src.is_symlink():
            raise ValueError("invalid cached artifact: " + m)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
        if digest(dst) != artifacts[m]:
            raise ValueError("cached artifact changed: " + m)
        reused[m] = artifacts[m]
    return eligible, {"previous_receipt_sha256": digest(prior), "oleans_sha256": reused}


def export(directory, tmp, hashes, receipt):
    directory.mkdir(parents=True, exist_ok=False)
    artifacts = {}
    for m in hashes:
        dst = target(directory / "lib", m)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(target(tmp, m), dst)
        artifacts[m] = digest(dst)
    for name, data in [("oleans", artifacts), ("sources", hashes)]:
        (directory / (name + ".json")).write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    shutil.copyfile(receipt, directory / "receipt.json")
