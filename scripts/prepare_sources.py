"""Prepare pinned release files and fresh Git origins for the clean checks.

This step is optional. It makes a failed download resumable without mixing
compiled files into any of the proof builds. Use separate directories per
Lean version. The only programs needed here are Git, wget and Python.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time

from clean_verify import FILES, GITHUB, INPUTS, NANODA_DIST, ROOT, TOOLS, require, sha


def retry(argv, cwd, env):
    for attempt in range(4):
        result = subprocess.run(argv, cwd=cwd, env=env)
        if not result.returncode:
            return
        if attempt == 3:
            result.check_returncode()
        time.sleep(2 ** attempt)


def archive(root, name, check, env):
    url, digest = FILES[name]
    path = root / name
    if not path.exists() and not check:
        print("Downloading", name, flush=True)
        part = name + ".part"
        retry(["wget", "-q", "-c", "--timeout=90", "--tries=2", "-O", part, url], root, env)
        require(sha(root / part) == digest, f"bad release SHA-256 for {part}")
        (root / part).rename(path)
    require(sha(path) == digest, f"bad release SHA-256 for {name}")
    print(digest, name, flush=True)


def repository(root, name, url, rev, tag, check, env, *, extra=None):
    """A named ref makes a shallow commit visible to subsequent fresh clones."""
    dest = root / (name + ".git")
    require(url.startswith(GITHUB) and not dest.is_symlink(), f"unexpected origin for {name}")

    def query(*args):
        return subprocess.check_output(["git", *args], cwd=dest, env=env, text=True).strip()

    if not dest.exists() and not check:
        subprocess.run(["git", "init", "--bare", "--quiet", dest.name], cwd=root,
                       env=env, check=True)
        (dest / "pinned-origin").write_text(url + "\n")
    require(dest.is_dir() and (dest / "pinned-origin").read_text().strip() == url,
            "use a dedicated prepare_sources directory")
    require(query("rev-parse", "--is-bare-repository") == "true", "expected a bare origin")

    def ensure(revision, ref, source):
        if not check and not (dest / ref).exists():
            retry(["git", "-c", "http.lowSpeedLimit=1000", "-c", "http.lowSpeedTime=120",
                   "fetch", "-q", "--depth=1", "--no-tags", url, source], dest, env)
            require(query("rev-parse", "FETCH_HEAD^{commit}") == revision,
                    f"wrong commit for {name}")
            query("update-ref", ref, "FETCH_HEAD")
        require(query("rev-parse", ref + "^{commit}") == revision, f"changed {name}")

    if tag:
        ensure(rev, "refs/tags/" + tag, "refs/tags/" + tag)
    ensure(rev, "refs/heads/pin", rev)
    if not check:
        query("symbolic-ref", "HEAD", "refs/heads/pin")
    require(query("rev-parse", "HEAD") == rev, f"wrong {name} HEAD")
    if extra:
        ensure(extra, "refs/heads/level", extra)
    subprocess.run(["git", "fsck", "--no-progress", "--no-dangling", "--connectivity-only"],
                   cwd=dest, env=env, check=True)
    print(rev, dest.name, flush=True)


def prepare(args):
    root = args.directory.resolve()
    if not args.check:
        root.mkdir(parents=True, exist_ok=True)
    if args.version == "424":
        pin, config = ROOT / "formal", INPUTS
    else:
        from lean437_verify import CONFIG
        pin, config = ROOT / "scripts/lean437", CONFIG
    lock = pin / "lake-manifest.json"
    require(sha(lock) == config[lock.name], "wrong manifest")
    marker = root / "version.txt"
    if not marker.exists() and not args.check:
        require(all(f.name in FILES or f.name.endswith(".part") for f in root.iterdir()),
                "select an empty directory or one containing only the release archives")
        marker.write_text(args.version + "\n")
    require(marker.read_text().strip() == args.version, "use a separate directory per version")
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull)
    for filename in FILES:
        if args.version == "424" or filename == NANODA_DIST + ".tar.zst":
            archive(root, filename, args.check, env)
    for p in json.loads(lock.read_bytes())["packages"]:
        name = "mathlib4" if p["name"] == "mathlib" else p["name"]
        tag = p["inputRev"] if name == "mathlib4" and args.version == "424" else None
        repository(root, name, p["url"], p["rev"], tag, args.check, env)
    if args.version == "424":
        for name, rev in TOOLS.items():
            repository(root, name, GITHUB + "leanprover/" + name + ".git", rev, "v4.24.0",
                       args.check, env)
    if args.lean4lean:
        from lean4lean_verify import LEVEL, REPO, VERSIONS
        repository(root, "lean4lean", REPO, VERSIONS[args.version].checker, None,
                   args.check, env, extra=LEVEL if args.version == "424" else None)
    print("Pinned archives and Git origins verified.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", required=True, type=Path)
    parser.add_argument("--version", choices=("424", "437"), default="424")
    parser.add_argument("--lean4lean", action="store_true", help="include the supplemental checker")
    parser.add_argument("--check", action="store_true", help="check existing inputs without fetching")
    if sys.version_info < (3, 10):
        parser.error("Python 3.10+ required")
    prepare(parser.parse_args())
