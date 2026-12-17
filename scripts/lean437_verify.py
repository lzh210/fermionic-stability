"""Standalone Lean 4.37 rebuild and comparison with Con-Leche and Con-Ron.

No compiler, proof object, mathematical library, or checker binary is
imported from the working tree. Use the sibling release patches to
adapt the proof scripts. The five problem files may not change.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import platform
import resource
import shutil
import subprocess
from time import monotonic

import export_audit as export
from clean_verify import Build, ROOT, NANODA_DIST, collect, require, sha
from model_verify import EXTRA_INPUTS, SOURCE

SCRIPTS = ROOT / "scripts"
PIN = SCRIPTS / "lean437"
LEAN = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
CONFIG = {
    "lake-manifest.json": "c66f609b878c3e45396165485c25559f5d422ccb78d3d809d5a1406ff7d31fa8",
    "lakefile.toml": "ac16dca3c5560083b79770c61072113dcd1c8022b7e45573a61a02a34979bf8c",
    "lean-toolchain": "32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e",
}
COMMANDS = {
    "con-leche": "4f427da707e247bb9fc63e67ec92fdde3dd73a172d3945af84bec56485324f06",
    "con-ron": "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de",
    "leanexport": "4f5226680a15811444273975284fcb78cf7f8e6af7afa6312ab41a5b945b8542",
}


class Rebuild(Build):
    def __init__(self, args):
        super().__init__(args)
        if self.module == SOURCE.module:
            self.problem = SOURCE
            self.inputs.update(EXTRA_INPUTS)
        self.inputs.update(CONFIG)
        self.bin = self.root / NANODA_DIST / "bin"
        self.env["PATH"] = str(self.bin) + ":/usr/bin:/bin"
        self.exports = self.root / "exports"
        self.exports.mkdir()

    def setup(self):
        self.report("Lean 4.37.0, isolated source build on Linux x86-64,", self.jobs, "workers")
        self.run("extract", "tar", "--zstd", "-xf", self.archive(NANODA_DIST + ".tar.zst"),
                 cwd=self.root)
        version = self.query("lean", "--version")
        require(LEAN in version, "wrong Lean version")
        self.report(version)
        for program, digest in COMMANDS.items():
            require(sha(self.bin / program) == digest, f"unexpected {program}")
            self.report(digest, program)
        for path, digest in self.inputs.items():
            if path in CONFIG:
                shutil.copyfile(PIN / path, self.project / path)
            else:
                self.copy(path)
            self.report(digest, path)
        self.check_inputs()
        packages = self.project / ".lake" / "packages"
        packages.mkdir(parents=True)
        manifest = json.loads((self.project / "lake-manifest.json").read_text())
        for pkg in manifest["packages"]:
            name, url = pkg["name"], pkg["url"]
            mirror = "mathlib4.git" if name == "mathlib" else name + ".git"
            local = self.cache / mirror if self.cache else None
            origin = local.resolve().as_uri() if local and local.exists() else url
            dest = packages / name
            self.run("init-" + name, "git", "init", dest)
            self.query("git", "remote", "add", "origin", origin, cwd=dest)
            # Ask only for the pinned commit. A partial local origin can
            # contain all of its tree while lacking unrelated history.
            self.run("fetch-" + name, "git", "fetch", "--depth=1", "origin", pkg["rev"], cwd=dest)
            self.run("checkout-" + name, "git", "checkout", "--detach", pkg["rev"], cwd=dest)
            if origin != url:
                self.query("git", "remote", "set-url", "origin", url, cwd=dest)
                self.report("Using local Git origin for", name)
            self.verify_git(dest, pkg["rev"])
        path = self.query("lake", "env", "printenv", "LEAN_PATH")
        for entry in path.splitlines()[-1].split(":"):
            require(Path(entry).resolve().is_relative_to(self.root), f"nonlocal search path {entry}")
        for pkg in manifest["packages"]:
            self.verify_git(packages / pkg["name"], pkg["rev"])
        existing = [p.relative_to(self.project) for p in self.project.rglob("*.olean")]
        require(all(p.name == "lakefile.olean" for p in existing), "imported build artifacts")
        self.report("Prebuild .olean files", *existing)

    def dump(self, name, module, roots):
        dest = self.exports / f"{name}.ndjson"
        with dest.open("wb") as f, (self.root / f"{name}-export.log").open("wb") as log:
            subprocess.run(["lake", "env", "leanexport", module, "--", *roots],
                           stdout=f, stderr=log, cwd=self.project, env=self.env, check=True)
        self.report(sha(dest), dest.name, f"({dest.stat().st_size} bytes)")
        return dest

    def build(self, name, module):
        log = self.run(name, "lake", "build", module).read_text()
        require("PANIC" not in log and "declaration uses 'sorry'" not in log, "inspect " + name)
        self.report(log.splitlines()[-1])

    def verify(self):
        problem = self.problem
        export.META["lean"] = {"version": "4.37.0", "githash": LEAN}
        specfiles = set(collect(problem.statement, self.project))
        require(specfiles == set(self.inputs) - set(CONFIG), "non-standalone problem")
        self.build("problem", problem.statement)
        head = [*export.AXIOMS, *problem.definitions]
        kernel = self.dump("kernel", "Init", export.AXIOMS)
        spec = self.dump("spec", problem.statement, head)
        export.prefix(kernel, spec)
        export.inspect(spec, target=False, problem=problem)
        # This comparison-only module states the goal as an obligation.
        # It is never imported into the solution.
        goal = self.project / "ExternalStatement.lean"
        goal.write_text(f"import {problem.statement}\n\n"
                        f"axiom {problem.target} :\n  {problem.description}\n")
        self.run("challenge", "lake", "env", "lean", goal.name,
                 "-o", ".lake/build/lib/lean/ExternalStatement.olean")
        roots = [*head, problem.target]
        challenge = self.dump("challenge", "ExternalStatement", roots)
        export.prefix(spec, challenge)
        guard = {p: sha(p) for p in (spec, challenge, kernel)}
        files = collect(problem.module, self.sources)
        for name in files:
            self.copy(name)
        require(len(files) == (299 if problem == SOURCE else 281), "wrong proof closure")
        shutil.copyfile(PIN / "ExportRoots.lean", self.project / "ExportRoots.lean")
        patches = ["lean437.patch"]
        if problem == SOURCE:
            patches.append("lean437-model.patch")
        for name in patches:
            self.report(sha(SCRIPTS / name), name)
            self.run(name, "git", "apply", "--whitespace=nowarn", SCRIPTS / name)
        self.check_inputs()
        hashes = self.root / "sources.sha256"
        sources = sorted([*files, *CONFIG, "ExportRoots.lean"])
        hashes.write_text("".join(f"{sha(self.project / p)}  {p}\n" for p in sources))
        self.report(sha(hashes), hashes.name)
        self.build("solution", self.module)
        printer = self.project / "CheckClaim.lean"
        printer.write_text(f"import {self.module}\n\n#check {problem.target}\n"
                           f"#print axioms {problem.target}\n")
        report = self.run("statement", "lake", "env", "lean", printer.name).read_text()
        self.report(report.strip())
        require(f"'{problem.target}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                in report.splitlines(), "unexpected axioms")
        output = self.run("roots", "lake", "env", "lean", "--run", "ExportRoots.lean", self.module)
        extra = [json.loads(line) for line in output.read_text().splitlines()]
        names = [r["cli"] for r in extra]
        require(problem.target in names and len(names) == len(set(names)), "incorrect root list")
        proof = self.dump("proof", self.module, roots)
        all_decl = self.dump("all", self.module, [*roots, *names])
        export.prefix(spec, proof)
        export.prefix(proof, all_decl)
        count = export.inspect(all_decl, extra, problem=problem)
        self.report(count, "declarations, including", len(extra), "safe project constants.")
        # The two external tools count one record per mutual inductive
        # block, while the census counts its types, ctors, and recursors.
        for checker in ("con-ron", "con-leche"):
            out = self.run(checker, checker, "--verified", f"--jobs={self.jobs}",
                           "--progress=15s", "--compare", challenge.name, all_decl.name,
                           cwd=self.exports).read_text()
            require("1 axioms justified by the solution" in out and "(--verified)" in out
                    and f"axiom {problem.target} justified by the solution" in out,
                    f"unexpected {checker} output")
            self.report("\n".join(s for s in out.splitlines() if "justified" in s))
        self.check_inputs()
        self.run("sources", "sha256sum", "--check", hashes)
        for path, digest in guard.items():
            require(sha(path) == digest, f"changed {path}")
        self.report(f"External comparison completed in {monotonic()-self.start:.1f} s.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", required=True, type=Path)
    ap.add_argument("--archives", type=Path, help="pinned 4.37.0 archive and Git origins")
    ap.add_argument("--module", default=SOURCE.module, choices=(SOURCE.module, export.CLOSURE.module))
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    require(platform.system() == "Linux" and platform.machine() == "x86_64",
            "Linux x86_64 required")
    require(args.jobs > 0, "invalid parallelism")
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < 536870912:
        resource.setrlimit(resource.RLIMIT_STACK, (536870912, hard))
    build = Rebuild(args)
    build.setup()
    build.verify()

