#!/usr/bin/env python3
"""Prepare a separate, pinned Axiom Math tree for the arithmetic proofs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess as sp
import tarfile

ROOT = Path(__file__).resolve().parent
REV = "c578e9b1b80b7d649bde82eb8f0ff02d176ae301"
DIGEST = "478ffd14b30ca3c131257f0c99b61a0b2daab6155560eb2c32f67455bd25abe8"
URL = "https://codeload.github.com/AxiomMath/erh-totally-real/tar.gz/" + REV


SHARED = ROOT.parent / "Shared Lean"
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)", re.M)


def module_source(m):
    base = SHARED if m.startswith("SharedLean.") else ROOT
    return base, Path(*m.split(".")).with_suffix(".lean")


def graph(top):
    deps = {}
    def visit(m):
        if m in deps:
            return
        base, rel = module_source(m)
        deps[m] = {n for n in IMPORT.findall((base / rel).read_text())
                   if n.split(".")[0] in {"SharedLean", "Colmez", "ColmezArithmetic"}}
        for n in deps[m]:
            visit(n)
    visit(top)
    return deps


def upstream_targets():
    """Use exactly the external roots selected by the local arithmetic import graph."""
    allowed = {"Lib", "New", "TauCeti", "DedekindZetaZeroFree"}
    targets = set()
    for name in graph("ColmezArithmetic"):
        for m in IMPORT.findall(Path(*module_source(name)).read_text()):
            if m.split(".")[0] in {"external", "main", "LiteratureInputs"} or \
                    m == "New.LiteratureInputs" or m.startswith("New.LiteratureInputs."):
                raise ValueError(f"forbidden literature import in {name}: {m}")
            if m.split(".")[0] in allowed:
                targets.add(m)
    if not targets:
        raise ValueError("no arithmetic dependencies selected")
    return sorted(targets)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def verify_archive(root, extract=False):
    archive = root / "source.tar.gz"
    if digest(archive) != DIGEST:
        raise ValueError("upstream source archive checksum mismatch")
    with tarfile.open(archive, "r:gz") as tf:
        for member in tf:
            parts = Path(member.name).parts
            if parts[0] != "erh-totally-real-" + REV or ".." in parts:
                raise ValueError(member.name)
            if member.isdir():
                continue
            if not member.isfile():
                raise ValueError(member.name)
            path = root.joinpath(*parts[1:])
            if root not in path.resolve().parents:
                raise ValueError(path)
            data = tf.extractfile(member).read()
            if extract and not path.exists():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            elif data != path.read_bytes():
                raise ValueError(f"upstream source mismatch: {path}")


def git_pins(root, prepare=False):
    """Check the git revisions and the only allowed local or vendored path dependency."""
    root = root.resolve()
    manifest = json.loads((root / "lake-manifest.json").read_text())
    if manifest["packagesDir"] != ".lake/packages" or manifest["lakeDir"] != ".lake":
        raise ValueError("unexpected Lake package directory")
    packages = manifest["packages"]
    names = [p["name"] for p in packages]
    if len(names) != len(set(names)):
        raise ValueError("duplicate dependency names")
    core = root == ROOT
    if core:
        path_name, rel = "SharedLean", "../Shared Lean"
    else:
        path_name = "FiniteAbelianGlobalReciprocityv2"
        rel = ".lake/packages/dedekind_zeta/vendor/class-field-theory"
    paths = [p for p in packages if p["type"] != "git"]
    if len(paths) != 1 or paths[0]["type"] != "path" or paths[0]["name"] != path_name:
        raise ValueError(f"expected only the {path_name} path dependency")
    package = paths[0]
    if (package["dir"] != rel or package.get("copy", False) or
            package["configFile"] != "lakefile.toml" or package["manifestFile"] != "lake-manifest.json"):
        raise ValueError(f"unexpected path package configuration: {package}")
    if not core and "dedekind_zeta" not in names:
        raise ValueError("the vendored path package has no pinned parent")
    git_packages = [p for p in packages if p["type"] == "git"]
    for p in git_packages:
        if (not re.fullmatch(r"[A-Za-z0-9_-]+", p["name"]) or p.get("subDir") is not None
                or not re.fullmatch(r"[0-9a-f]{40}", p["rev"])):
            raise ValueError(f"unexpected git package reference: {p}")

    def checkout(p):
        d = root / ".lake/packages" / p["name"]
        def git(*args):
            return sp.check_output(["git", "--no-optional-locks", *args], cwd=d, text=True).strip()
        if prepare and not (d / ".git").exists():
            d.mkdir(parents=True, exist_ok=True)
            git("init", "-q")
            git("remote", "add", "origin", p["url"])
        if prepare and sp.run(["git", "rev-parse", "--verify", "HEAD"], cwd=d,
                              capture_output=True).returncode:
            git("fetch", "--depth=1", "-q", "origin", p["rev"])
            git("checkout", "--detach", "-q", p["rev"])
        if Path(git("rev-parse", "--show-toplevel")).resolve() != d.resolve():
            raise ValueError(f"dependency is not a git checkout: {d}")
        if git("rev-parse", "HEAD") != p["rev"]:
            raise ValueError(f"dependency at unexpected revision: {d}")
        if git("status", "--porcelain", "--untracked-files=no"):
            raise ValueError(f"tracked dependency files have been modified: {d}")
        return p["name"], p["rev"]
    with ThreadPoolExecutor(3) as pool:
        pins = dict(pool.map(checkout, git_packages))
    # Validate after checkout, since a fresh preparation must first fetch the vendor.
    path = root / rel
    expected = SHARED if core else (root / ".lake/packages/dedekind_zeta").resolve() / "vendor/class-field-theory"
    if path.resolve(strict=True) != expected:
        raise ValueError(f"redirected path dependency: {path}")
    for filename in ("lakefile.toml", "lake-manifest.json"):
        candidate = path / filename
        if not candidate.is_file() or candidate.is_symlink():
            raise ValueError(f"missing or redirected package metadata: {candidate}")
    if not core:
        sp.check_output(["git", "--no-optional-locks", "ls-files", "--error-unmatch",
                         "vendor/class-field-theory/lakefile.toml",
                         "vendor/class-field-theory/lake-manifest.json"],
                        cwd=root / ".lake/packages/dedekind_zeta")
    return pins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="dedicated build directory outside this project")
    args = parser.parse_args()
    d = args.directory.resolve()
    if d == ROOT or ROOT in d.parents:
        parser.error("use a separate build directory")
    d.mkdir(parents=True, exist_ok=True)
    archive = d / "source.tar.gz"
    if not archive.exists():
        sp.run(["curl", "-fsSL", "--retry", "3", URL, "-o", "source.tar.gz.part"], cwd=d, check=True)
        (d / "source.tar.gz.part").replace(archive)
    verify_archive(d, extract=True)
    git_pins(d, prepare=True)
    targets = upstream_targets()
    sp.run(["lake", "exe", "cache", "get"], cwd=d, check=True)
    sp.run(["lake", "build", *targets], cwd=d, check=True)


if __name__ == "__main__":
    main()
