"""Rebuild a private Tau Ceti overlay for the pinned DedekindZetaZeroFree snapshot.

The latter vendors parts of Tau Ceti under different module names. Lean
cannot simultaneously import the two definitions of e.g. equivProdOfIsCompl.
Apply a consistent source rename to the affected families of declarations.
The two checkouts and the rest of their compiled libraries remain untouched.
"""
from __future__ import annotations
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess as sp
import sys

from prepare_upstream import IMPORT, upstream_targets

FAMILIES = ('equivProdOfIsCompl', 'resSubrepresentationOrderIso',
            'normalizerQuotient', 'forget₂Rep', 'forget₂_additive', 'moduleFinite_forget₂_obj',
            'tensorComponent',
            'trace_piMap', 'asModuleEquiv_apply', 'asModuleEquiv_symm_apply',
            'finrank_moduleCat_asModule')
ARTIFACTS = ('.olean', '.olean.server', '.olean.private', '.ir')


def resolve(upstream):
    package = upstream / '.lake/packages/TauCeti'
    todo = [m for m in upstream_targets() if m.startswith('TauCeti.')]
    if not todo:
        raise ValueError("no Tau Ceti imports in the arithmetic graph")
    deps, changed, sources = {}, set(), {}
    while todo:
        m = todo.pop()
        if m in deps:
            continue
        path = Path(*m.split('.')).with_suffix('.lean')
        text = (package / path).read_text()
        deps[m] = {n for n in IMPORT.findall(text) if n.startswith('TauCeti.')}
        todo.extend(deps[m])
        edited = text
        for name in FAMILIES:
            edited = edited.replace(name, 'colmez_' + name)
        if edited != text:
            changed.add(m)
        sources[m] = (path, edited)
    while True:
        more = {m for m in deps if deps[m] & changed} - changed
        if not more:
            break
        changed.update(more)
    return {m: deps[m] & changed for m in changed}, sources


def _cache_key(upstream):
    # Preserve the existing toolchain + manifest key and binary stamp format.
    return hashlib.sha256(((upstream / 'lean-toolchain').read_text() +
                           (upstream / 'lake-manifest.json').read_text()).encode()).hexdigest()


def _module_key(key, source_hash, dependencies, receipt):
    payload = key + source_hash + ''.join(receipt[k] for k in sorted(dependencies))
    return hashlib.sha256(payload.encode()).hexdigest()


def _stamp(target):
    h = hashlib.sha256()
    for ext in ARTIFACTS:
        part = target.with_suffix(ext)
        if not part.is_file():
            return None
        h.update(hashlib.sha256(part.read_bytes()).digest())
    return h.hexdigest()


def _read_index(path):
    def unique_entries(items):
        entries = dict(items)
        if len(entries) != len(items) or any(not isinstance(v, str) for v in entries.values()):
            raise ValueError(f"duplicate or malformed overlay entries in {path}")
        return entries
    entries = json.loads(path.read_text(), object_pairs_hook=unique_entries)
    if not isinstance(entries, dict):
        raise ValueError(f"expected an overlay index in {path}")
    return entries


def _inventory(upstream, deps, sources, *, partial=False):
    """Check every directory, regular file and link before reusing the overlay.

    A build may fill missing entries. It must never write through a link or
    silently use a stale regular object in place of a symlink.
    """
    out = upstream / '.lake/colmez-compat'
    src = upstream / '.lake/packages/TauCeti/.lake/build/lib/lean'
    if out.resolve() != out:
        raise ValueError(f"redirected compatibility directory: {out}")
    files = {out / 'modules.json': None, out / 'sources.json': None}
    for m, (path, _) in sources.items():
        if m in deps:
            files[out / 'src' / path] = None
            # Lean 4.36 emits this sidecar when compiling a module directly.
            # Track it separately to retain the four-file cache stamp.
            files[out / 'lib/lean' / path.with_suffix('.ir.sig')] = None
        for ext in ARTIFACTS:
            rel = path.with_suffix(ext)
            original = src / rel
            if m not in deps and (not original.is_file() or original.is_symlink()):
                raise ValueError(f"missing or redirected original artifact: {original}")
            files[out / 'lib/lean' / rel] = None if m in deps else original
    directories = {out}
    for f in files:
        d = f.parent
        while d not in directories:
            directories.add(d)
            d = d.parent
    if partial and not out.exists():
        return
    todo = [out]
    while todo:
        directory = todo.pop()
        with os.scandir(directory) as entries:
            for entry in entries:
                path = Path(entry.path)
                if path in directories and entry.is_dir(follow_symlinks=False):
                    todo.append(path)
                    continue
                if path not in files:
                    raise ValueError(f"unexpected compatibility entry: {path}")
                dest = files.pop(path)
                if dest is not None:
                    if not entry.is_symlink() or path.readlink() != dest:
                        raise ValueError(f"wrong compatibility link: {path} (expected {dest})")
                else:
                    info = entry.stat(follow_symlinks=False)
                    if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
                        raise ValueError(f"expected a private regular overlay file: {path}")
    if files and not partial:
        raise ValueError(f"missing compatibility entries: {sorted(files)[:4]}")


def verify_overlay(upstream):
    """Read-only verification. Compare snapshots before and after the local build.

    Unchanged originals are trusted upstream Lake outputs. Hash them independently
    to detect in-run changes without altering the historical rebuild keys.
    """
    upstream = Path(upstream).resolve()
    out = upstream / '.lake/colmez-compat'
    deps, sources = resolve(upstream)
    _inventory(upstream, deps, sources)
    hashes = _read_index(out / 'sources.json')
    receipt = _read_index(out / 'modules.json')
    if set(hashes) != set(deps) or set(receipt) != set(deps):
        raise ValueError("compatibility indices do not match the import graph")
    originals, signatures = {}, {}
    for m, (path, data) in sources.items():
        if m in deps:
            expected = hashlib.sha256(data.encode()).hexdigest()
            actual = hashlib.sha256((out / 'src' / path).read_bytes()).hexdigest()
            if actual != expected or hashes[m] != expected:
                raise ValueError(f"compatibility source mismatch: {m}")
            sig = out / 'lib/lean' / path.with_suffix('.ir.sig')
            signatures[m] = hashlib.sha256(sig.read_bytes()).hexdigest()
        else:
            original = upstream / '.lake/packages/TauCeti/.lake/build/lib/lean' / path
            stamp = _stamp(original)
            if stamp is None:
                raise ValueError(f"missing original artifacts: {m}")
            originals[m] = stamp
    key = _cache_key(upstream)
    checked = {}
    pending = set(deps)
    while pending:
        ready = {m for m in pending if deps[m] <= checked.keys()}
        if not ready:
            raise ValueError("cyclic Tau Ceti imports")
        for m in ready:
            path = sources[m][0]
            d = _module_key(key, hashes[m], deps[m], checked)
            stamp = _stamp(out / 'lib/lean' / path)
            if stamp is None or receipt[m] != d + ':' + stamp:
                raise ValueError(f"compatibility key or artifact mismatch: {m}")
            checked[m] = receipt[m]
        pending.difference_update(ready)
    return {'sources': hashes, 'modules': checked, 'originals': originals, 'signatures': signatures}


def build(upstream, lean, leanpath, jobs=3):
    upstream = Path(upstream).resolve()
    src = upstream / '.lake/packages/TauCeti/.lake/build/lib/lean'
    out = upstream / '.lake/colmez-compat'
    tree = out / 'src'
    lib = out / 'lib/lean'
    deps, sources = resolve(upstream)
    _inventory(upstream, deps, sources, partial=True)
    lib.mkdir(exist_ok=True, parents=True)
    print(f'Preparing {len(deps)} Tau Ceti modules alongside {len(sources)-len(deps)} unchanged modules', flush=True)
    hashes = {}
    for m, (path, data) in sources.items():
        target = lib / path.with_suffix('.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        if m not in deps:
            for ext in ARTIFACTS:
                f = src / path.with_suffix(ext)
                g = lib / path.with_suffix(ext)
                if not g.is_symlink():
                    g.symlink_to(f)
            continue
        g = tree / path
        g.parent.mkdir(exist_ok=True, parents=True)
        if not g.is_file() or g.read_text() != data:
            g.write_text(data)
        hashes[m] = hashlib.sha256(data.encode()).hexdigest()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lib), *map(str,leanpath)]), LEAN_NUM_THREADS='1')
    key = _cache_key(upstream)
    old = out/'modules.json'
    receipt = _read_index(old) if old.is_file() else {}
    if set(receipt) - set(deps):
        raise ValueError("obsolete compatibility entries, use a fresh build directory")
    pending = set(deps)
    built = set()
    def work(m):
        path = sources[m][0]
        target = lib / path.with_suffix('.olean')
        d = _module_key(key, hashes[m], deps[m], receipt)
        previous = receipt.get(m, '')
        signature = target.with_suffix('.ir.sig')
        if previous.startswith(d + ':') and signature.is_file() and previous[65:] == _stamp(target):
            return m,previous
        proc = sp.run([lean, '-o', str(target), str(path)],cwd=tree,env=env,
                      stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
        if proc.returncode != 0 or re.search(r'\bdeclaration uses .sorry.', proc.stdout):
            print(proc.stdout[-4800:], flush=True)
            raise RuntimeError('Compatibility build failed in '+m)
        print('Compiled '+m,flush=True)
        artifact = _stamp(target)
        if not artifact or not signature.is_file():
            raise RuntimeError('Incomplete Lean artifacts for '+m)
        return m,d + ':' + artifact
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        running = set()
        while pending or running:
            ready = sorted(m for m in pending if deps[m] <= built)
            for m in ready[:jobs-len(running)]:
                pending.remove(m)
                running.add(pool.submit(work,m))
            if not running:
                raise RuntimeError('Cyclic Tau Ceti imports')
            done,running = cf.wait(running,return_when=cf.FIRST_COMPLETED)
            for fut in done:
                m,d = fut.result()
                receipt[m] = d
                built.add(m)
            old.write_text(json.dumps(receipt,sort_keys=True,indent=1)+'\n')
    (out/'sources.json').write_text(json.dumps(hashes,indent=1,sort_keys=True)+'\n')
    print(f'Checked {len(built)} modules in the compatibility overlay',flush=True)
    return lib

if __name__=='__main__':
    upstream = Path(sys.argv[1]).resolve()
    lean = sp.check_output(['lake','env','which','lean'],cwd=upstream,text=True).strip()
    paths = sp.check_output(['lake','env','printenv','LEAN_PATH'],cwd=upstream,text=True).strip().split(os.pathsep)
    build(upstream,lean,[upstream/p for p in paths if p],int(sys.argv[2]) if len(sys.argv)>2 else 3)
