#!/usr/bin/env python3
"""Verify the bundled SharedLean sources locally without fetching or writing files."""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PIN = "9087808616f89cc7615c60d402122c80699f2e9d"
MANIFEST_SHA256 = "57d87ae12ec854bca4067dcb63e49b8862377b52fd53f2202883812a651a04f4"
DEST = ROOT / "Shared Lean"


def check_sources():
    raw = (ROOT / "SharedSources.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != MANIFEST_SHA256:
        raise ValueError("SharedSources.json differs from the reviewed source list")
    manifest = json.loads(raw)
    files = manifest["files"]
    if manifest["commit"] != PIN or len(files) != 64:
        raise ValueError("Unexpected SharedLean revision or source count")

    # Walk the actual tree, including hidden files. Never follow links outside it.
    base = DEST / "SharedLean"
    if base.resolve() != base or not base.is_dir():
        raise ValueError("Missing or redirected SharedLean directory")
    found = set()
    for path in base.rglob("*"):
        name = path.relative_to(DEST).as_posix()
        if path.is_symlink():
            raise ValueError(f"Unexpected symlink: {name}")
        if path.is_dir():
            continue
        if not path.is_file() or path.suffix != ".lean" or name not in files:
            raise ValueError(f"Unexpected SharedLean input: {name}")
        data = path.read_bytes()
        oid = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        if oid != files[name]:
            raise ValueError(f"Git blob mismatch: {name}")
        found.add(name)
    missing = sorted(files.keys() - found)
    if missing:
        raise ValueError(f"Missing SharedLean inputs: {missing}")
    print(f"Checked {len(found)} local SharedLean paths and Git blobs at {PIN}.")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    check_sources()
