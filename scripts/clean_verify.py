"""Rebuild from source, seal the problem and replay the Lean development.

Linux x86_64. Use an empty working directory on a filesystem with space
for the pinned Lean distribution, Git checkouts, builds and kernel exports.
The optional archive directory caches release tarballs with known
SHA-256 and optionally Git origins with pinned commits. No local .olean,
Mathlib cache, project plugin or Git mirror needed.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import platform
import re
import resource
import shutil
import subprocess
import sys
from time import monotonic

from export_audit import BASIC, CLOSURE, NANODA_SHA256, require, sha

ROOT = Path(__file__).resolve().parents[1]
LEAN = "lean-4.24.0-linux"
NANODA_DIST = "lean-4.37.0-linux"
GITHUB = "https://github.com/"
LEAN_RELEASE = GITHUB + "leanprover/lean4/releases/download/"
FILES = {
    f"{LEAN}.tar.zst": (
        LEAN_RELEASE + f"v4.24.0/{LEAN}.tar.zst",
        "b14f5e5159219dd1a1956c3b806813319f5e94ccd5bdfd56f54520609a5bb5ec"),
    f"{NANODA_DIST}.tar.zst": (
        LEAN_RELEASE + f"v4.37.0/{NANODA_DIST}.tar.zst",
        "7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43"),
    "ProofWidgets4.tar.gz": (
        GITHUB + "leanprover-community/ProofWidgets4/releases/download/v0.0.74/ProofWidgets4.tar.gz",
        "c55e692bcf8de76c5be780666e07d0c0cd523100c86fc6eb7197c65808edff74"),
}
TOOLS = {"lean4checker": "da26eb05e9959402afcb9bd6dfe5dc4f700f70d6",
         "lean4export": "f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd"}
CLOSURE_FILE = {"Stability/PhysicalClosure.lean":
                "3e17aa953ca661241876aed10a178ade05515b139725cf9bf0c9d465f405d093"}
INPUTS = {
    "lean-toolchain": "42779d67b81608af8a12aa4328d2ab47ca201925b3b2bd68369587b5340bb434",
    "lakefile.toml": "59b47ca87868eb717a1dfc79c1fbb971c7e0856cb4cb3698c242bfb6f2f251bb",
    "lake-manifest.json": "6cc2df5478dcc967e337422c1fbf6985723c2c1ad608ffc68f447e4395c8e81d",
    "Stability/PhysicalModel.lean": "62d03570df510b4af85427e7aad9a295b5c53088bcf5b1339eca52f9fe022c1f",
    "Stability/PhysicalAudit.lean": "ad26acce241ee139c63bf84f56d15fe38af3d2b0df7dd45f1a04e2016516c33f",
}


def collect(start, source):
    """Only copy the requested import closure. Imports here are one per line."""
    stack = [start]
    found = set()
    while stack:
        name = stack.pop()
        filename = name.replace(".", "/") + ".lean"
        if filename not in found:
            found.add(filename)
            text = (source / filename).read_text()
            for dep in re.findall(r"(?m)^import +(Stability(?:\.\w+)*) *$", text):
                stack.append(dep)
    return sorted(found)


class Build:
    def __init__(self, args):
        self.root = root = args.work.resolve()
        root.mkdir(parents=True, exist_ok=True)
        require(not any(root.iterdir()), "use an empty work directory")
        (root / "home").mkdir()
        self.project = root / "project"
        self.project.mkdir()
        self.cache = args.archives.resolve() if args.archives else None
        self.module = args.module
        self.problem = BASIC if self.module == BASIC.module else CLOSURE
        self.inputs = dict(INPUTS)
        if self.problem == CLOSURE:
            self.inputs.update(CLOSURE_FILE)
        self.jobs = str(args.jobs)
        self.env = {"HOME": str(root / "home"), "LANG": "C.UTF-8",
                    "PATH": str(root / LEAN / "bin") + ":/usr/bin:/bin",
                    "LEAN_NUM_THREADS": self.jobs, "LAKE_NO_CACHE": "true",
                    "MATHLIB_NO_CACHE_ON_UPDATE": "1", "GIT_CONFIG_NOSYSTEM": "1",
                    "GIT_TERMINAL_PROMPT": "0"}
        self.start = monotonic()
        self.checksums = {}
        self.binaries = {}
        self.sources = ROOT / "formal"

    def report(self, *message):
        msg = " ".join(map(str, message))
        print(msg, flush=True)
        with (self.root / "report.txt").open("a") as f:
            print(msg, file=f)

    def run(self, label, *cmd, cwd=None):
        log = self.root / f"{label}.log"
        print(f"Running {label}", flush=True)
        begin = monotonic()
        with log.open("wb") as f:
            result = subprocess.run(cmd, env=self.env, cwd=cwd or self.project,
                                    stdout=f, stderr=subprocess.STDOUT)
        if result.returncode != 0:
            print(log.read_text(errors="replace")[-2000:], file=sys.stderr)
            raise RuntimeError(f"{label} exited {result.returncode}, see {log}")
        self.report(f"{label} passed in {monotonic()-begin:.1f} s")
        return log

    def query(self, *cmd, cwd=None):
        return subprocess.check_output(cmd, cwd=cwd or self.project,
                                       env=self.env, text=True).strip()

    def archive(self, filename):
        url, digest = FILES[filename]
        if self.cache is None:
            path = self.root / filename
            self.run("download-" + filename, "wget", "-q", "-O", path, url)
        else:
            path = self.cache / filename
        require(sha(path) == digest, f"unexpected hash for {filename}")
        self.report(digest, filename)
        return path

    def verify_git(self, tree, commit):
        rev = self.query("git", "rev-parse", "HEAD", cwd=tree)
        require(rev == commit, f"unexpected revision for {tree.name}")
        require(not self.query("git", "status", "--porcelain", "--untracked-files=no", cwd=tree),
                f"modified tracked files for {tree.name}")
        self.report(rev, tree.name)

    def copy(self, filename):
        src = self.sources / filename
        require(src.is_file() and not src.is_symlink(), f"bad source {src}")
        dest = self.project / filename
        dest.parent.mkdir(exist_ok=True, parents=True)
        if filename not in self.checksums:
            require(not dest.exists(), f"refusing overwrite {filename}")
            shutil.copyfile(src, dest)
            self.checksums[filename] = sha(dest)
        require(sha(src) == self.checksums[filename] == sha(dest), f"changed {filename}")

    def check_inputs(self):
        for name, expected in self.inputs.items():
            require(sha(self.project / name) == expected, f"unrecognized specification {name}")

    def setup(self):
        self.report(f"Linux x86_64, {self.jobs} threads, isolated HOME, project {self.module}")
        self.report("Source build with LAKE_NO_CACHE=true and MATHLIB_NO_CACHE_ON_UPDATE=1")
        self.run("extract-lean", "tar", "--zstd", "-xf", self.archive(f"{LEAN}.tar.zst"),
                 cwd=self.root)
        self.run("extract-nanoda", "tar", "--zstd", "-xf",
                 self.archive(f"{NANODA_DIST}.tar.zst"), f"{NANODA_DIST}/bin/nanoda_bin",
                 cwd=self.root)
        self.nanoda = self.root / NANODA_DIST / "bin" / "nanoda_bin"
        require(sha(self.nanoda) == NANODA_SHA256, "unexpected Nanoda binary")
        self.report(self.query("lean", "--version"))
        self.report(self.query("lake", "--version"))
        for name, expected in self.inputs.items():
            require(sha(self.sources / name) == expected, f"unexpected input file {name}")
            self.report(expected, name)
            if not name.endswith(".lean"):
                self.copy(name)
        pkgs = json.loads((self.project / "lake-manifest.json").read_bytes())["packages"]
        packages = self.project / ".lake" / "packages"
        packages.mkdir(parents=True, exist_ok=True)
        lib = next(p for p in pkgs if p["name"] == "mathlib")
        source = lib["url"]
        if self.cache and (self.cache / "mathlib4.git").exists():
            # file:// asks git to construct a new clone of the pinned revision.
            # No files from the working tree or build products are copied.
            self.report("Using a local Git origin for the pinned Mathlib source.")
            source = (self.cache / "mathlib4.git").resolve().as_uri()
        self.run("mathlib", "git", "clone", "--depth=1", "--branch", lib["inputRev"],
                 source, packages / "mathlib")
        if source != lib["url"]:
            self.query("git", "remote", "set-url", "origin", lib["url"], cwd=packages / "mathlib")
        self.verify_git(packages / "mathlib", lib["rev"])
        for pkg in pkgs:
            name = pkg["name"]
            if name == "mathlib" or not self.cache:
                continue
            mirror = self.cache / f"{name}.git"
            if mirror.exists():
                self.report("Using local Git origin for", name)
                self.run(f"local-{name}", "git", "clone", "--no-checkout",
                         mirror.resolve().as_uri(), packages / name)
                self.run(f"checkout-{name}", "git", "checkout", "--detach", pkg["rev"],
                         cwd=packages / name)
                self.query("git", "remote", "set-url", "origin", pkg["url"], cwd=packages / name)
        pathfile = self.run("clone", "lake", "-v", "env", "printenv", "LEAN_PATH")
        for p in pathfile.read_text().strip().splitlines()[-1].split(":"):
            require(Path(p).resolve().is_relative_to(self.root), f"nonlocal path {p}")
        for pkg in pkgs:
            self.verify_git(packages / pkg["name"], pkg["rev"])
        target = packages / "proofwidgets" / ".lake" / "build"
        target.mkdir(parents=True, exist_ok=True)
        self.run("javascript-only", "tar", "-xzf", self.archive("ProofWidgets4.tar.gz"),
                 "-C", target, "./js/")
        existing = sorted(self.project.rglob("*.olean"))
        require(all(p.name == "lakefile.olean" and p.parent.name == ".lake" for p in existing),
                "unexpected .olean before compilation")
        self.report("Prebuild project .olean files", *[p.relative_to(self.project) for p in existing])
        for name, rev in TOOLS.items():
            folder = self.root / name
            origin = GITHUB + f"leanprover/{name}.git"
            if self.cache and (self.cache / f"{name}.git").exists():
                self.report("Using local Git origin for", name)
                origin = (self.cache / f"{name}.git").resolve().as_uri()
            self.run("clone-" + name, "git", "clone", "--depth=1", "--branch", "v4.24.0",
                     origin, folder, cwd=self.root)
            self.verify_git(folder, rev)
            self.run("build-" + name, "lake", "build", name, cwd=folder)
            self.binaries[name] = folder / ".lake" / "build" / "bin" / name

    def export_check(self, action):
        args = [sys.executable, "-I", ROOT / "scripts" / "export_audit.py", action,
                "--formal", self.project, "--work", self.root / "exports",
                "--exporter", self.binaries["lean4export"], "--nanoda", self.nanoda,
                "--jobs", self.jobs]
        if self.problem == CLOSURE:
            args.append("--closure")
        if action == "check":
            args += ["--every", "--module", self.module]
        log = self.run(action, *args)
        self.report(log.read_text().strip())

    def verify(self):
        for name in self.inputs:
            self.copy(name)
        self.check_inputs()
        contents = set(collect(self.problem.statement, self.project))
        require(contents == {s for s in self.inputs if s.endswith(".lean")}, "non-standalone problem")
        log = self.run("problem", "lake", "build", self.problem.statement)
        self.report(log.read_text().splitlines()[-1])
        self.export_check("seal")
        guard = {x: sha(self.root / "exports" / f"{x}.ndjson") for x in ("kernel", "spec")}
        self.check_inputs()
        prints = ["PhysicalAudit.lean"]
        if self.problem == CLOSURE:
            prints.append("PhysicalClosureAudit.lean")
        scripts = ["ExportRoots.lean"]
        if self.problem == CLOSURE:
            scripts.append("DependencyAudit.lean")
        for name in [*collect(self.module, self.sources), *prints, *scripts]:
            self.copy(name)
        hashes = self.root / "sources.sha256"
        hashes.write_text("".join(f"{h}  {s}\n" for s, h in sorted(self.checksums.items())))
        self.report(sha(hashes), hashes.name, f"({len(self.checksums)} files)")
        log = self.run("solution", "lake", "build", self.module)
        text = log.read_text()
        self.report(text.splitlines()[-1])
        require("declaration uses 'sorry'" not in text, "incomplete proof")
        for filename, prob in zip(prints, (BASIC, CLOSURE)):
            log = self.run(filename[:-5], "lake", "env", "lean", filename)
            line = f"'{prob.target}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            require(line in log.read_text().splitlines(), "unexpected theorem axioms")
            self.report(line)
        if self.problem == CLOSURE:
            dep = self.run("dependencies", "lake", "env", "lean", "--run",
                           "DependencyAudit.lean", "--physical")
            require(dep.read_text().strip().endswith("Dependency audit passed."),
                    "incomplete dependency report")
            self.report(dep.read_text().strip())
        self.export_check("probe")
        self.export_check("check")
        for x, digest in guard.items():
            require(sha(self.root / "exports" / f"{x}.ndjson") == digest, "changed problem export")
        self.check_inputs()
        # A unique root avoids prefix matching in the lean4checker command line.
        (self.project / "FreshRoot.lean").write_text(f"import {self.module}\n")
        self.run("wrapper", "lake", "env", "lean", "FreshRoot.lean", "-o",
                 ".lake/build/lib/lean/FreshRoot.olean")
        log = self.run("fresh", "lake", "env", self.binaries["lean4checker"],
                       "--fresh", "--verbose", "FreshRoot")
        require(log.read_text().strip() == "replaying FreshRoot with --fresh",
                "unexpected lean4checker output")
        self.report(f"lean4checker --fresh succeeded on FreshRoot importing {self.module}.")
        for name, digest in self.checksums.items():
            require(sha(self.project / name) == digest, f"changed project file {name}")
        self.report(f"Clean verification succeeded in {monotonic()-self.start:.1f} s.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", required=True, type=Path)
    ap.add_argument("--archives", type=Path, help="directory containing all three pinned release archives")
    ap.add_argument("--module", choices=[BASIC.module, CLOSURE.module, "Stability"],
                    default=CLOSURE.module)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    require(platform.system() == "Linux" and platform.machine() == "x86_64",
            "Linux x86_64 required")
    require(args.jobs > 0, "invalid parallelism")
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < 536870912:
        resource.setrlimit(resource.RLIMIT_STACK, (536870912, hard))
    build = Build(args)
    build.setup()
    build.verify()


if __name__ == "__main__":
    main()
