"""Supplemental replay of the frozen theorem with a source-built Lean4Lean.

Run on the output of model_verify.py (4.24) or lean437_verify.py (4.37),
in both cases on the 299-module graph. Patches are scoped to this checker,
kept separate from the proof and other kernel runs. See VERIFICATION.md.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import resource
import subprocess
import sys
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parent))
from export_audit import AXIOMS, require, sha  # noqa: E402
from model_verify import SOURCE  # noqa: E402

REPO = "https://github.com/digama0/lean4lean.git"
LEVEL = "bc9a736be9c318209992e91ef6a218864b817dcf"
LEVEL_SHA = "4ef8c56be9cd08196b4c51ec5528058387caf4340fe9b4c0085409c14b0633b5"


@dataclass(frozen=True)
class Version:
    lean: str
    lean_commit: str
    sources: str
    checker: str
    patch: str
    batteries: str


VERSIONS = {
    "424": Version(
        "4.24.0", "797c613eb9b6d4ec95db23e3e00af9ac6657f24b",
        "cb679e7eca83fbd133e116f1ee12323fb67425592afa3c335d699c7fb5761198",
        "4faf51403bc4cb35cf6666d91fc9c938ae46d3aa",
        "62192ebf082f188a81fde2b4190702863fc0cd9f87a27ed9908ce3668e954c04",
        "8da40b72fece29b7d3fe3d768bac4c8910ce9bee"),
    "437": Version(
        "4.37.0", "8ace68f13a4e75a6379035dc8cb6366221ca8c1d",
        "200a386ae9fc38ef72bb4cda1adf76b016e13d7037780c8d65fb3e27f7af9240",
        "d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436",
        "c2d285574f62530b701e95750318e9caef8460b03fd884995fa3b28bfea0a5c6",
        "18769424d1fbdc9c879be31a1c59d2f3aa5622b1"),
}


def census(log: Path) -> list[str]:
    """Check the target, the declarations submitted and the reported census."""
    lines = log.read_text().splitlines()
    require(lines[0] == f"replaying {SOURCE.module} with --fresh", "wrong project")
    require(lines[-2] == f"checked target {SOURCE.target}", "unchecked target")
    added = [s for s in lines if s.startswith("adding ")]
    require(added[-1] == f"adding thmDecl {SOURCE.target}", "wrong last declaration")
    require(lines[-1] == f"checked {len(added)} declarations", "mismatched count")
    axioms = [s.split()[-1] for s in added if s.startswith("adding axiomDecl ")]
    require(sorted(axioms) == sorted(AXIOMS), "unexpected axiom")
    cells = re.compile(r"adding thmDecl Stability\.cell_(heavy|light)_(\d{3})$")
    names = [(m[1], m[2]) for s in added if (m := cells.fullmatch(s))]
    expected = [(kind, f"{i:03d}") for kind, size in [("heavy", 150), ("light", 445)]
                for i in range(size)]
    require(sorted(names) == expected, "wrong certificate cells")
    for name in SOURCE.definitions:
        require(f"adding defnDecl {name}" in added, f"missing statement {name}")
    return [lines[0], "Axioms " + " ".join(axioms),
            "150 heavy and 445 light cell theorem names checked.",
            "All five problem predicates present.", *lines[-3:]]


def main(args):
    started = monotonic()
    version = VERSIONS[args.version]
    source = args.verification.resolve(strict=True)
    project = source / "project"
    manifest = source / "sources.sha256"
    work = args.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    require(not any(work.iterdir()), "use an empty work directory")
    root = work / "lean4lean"
    root.mkdir()
    home = work / "home"
    home.mkdir()
    toolchain = source / f"lean-{version.lean}-linux"
    env = {"HOME": str(home), "LANG": "C.UTF-8", "PATH": str(toolchain / "bin") + ":/usr/bin:/bin",
           "LEAN_NUM_THREADS": str(args.jobs), "LAKE_NO_CACHE": "true",
           "MATHLIB_NO_CACHE_ON_UPDATE": "1", "GIT_CONFIG_NOSYSTEM": "1", "GIT_TERMINAL_PROMPT": "0"}

    def report(*msg):
        with (work / "report.txt").open("a") as f:
            print(*msg, file=f)
        print(*msg, flush=True)

    def run(label, *cmd, cwd=root):
        log = work / f"{label}.log"
        print(f"Running {label}", flush=True)
        start = monotonic()
        with log.open("wb") as f:
            status = subprocess.run(cmd, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT)
        if status.returncode != 0:
            print(log.read_text(errors="replace")[-1300:], file=sys.stderr)
            raise RuntimeError(f"{label} failed, see {log}")
        report(f"{label} passed in {monotonic()-start:.1f} s")
        return log

    def check_sources(label):
        require(sha(manifest) == version.sources, "unrecognized source manifest")
        run(label, "sha256sum", "--check", manifest, cwd=project)

    def query(*cmd, cwd=root):
        return subprocess.check_output(cmd, cwd=cwd, env=env, text=True).strip()

    def checkout(name, url, dest, rev):
        origin = url
        if args.archives:
            local = args.archives / (name + ".git")
            if local.exists():
                origin = local.resolve().as_uri()
                report("Using local Git origin for", name)
        run("init-" + name, "git", "init", dest)
        query("git", "remote", "add", "origin", origin, cwd=dest)
        run("fetch-" + name, "git", "fetch", "--depth=1", "origin", rev, cwd=dest)
        run("checkout-" + name, "git", "checkout", "--detach", rev, cwd=dest)
        require(query("git", "rev-parse", "HEAD", cwd=dest) == rev, f"wrong revision of {name}")
        require(not query("git", "status", "--porcelain", cwd=dest), "dirty checkout")
        report(rev, name)

    check_sources("before")
    report(version.sources, "sources.sha256")
    require((toolchain / "bin/lean").is_file(), "missing compiler")
    lean = query("lean", "--version")
    require(version.lean_commit in lean, "wrong Lean toolchain")
    report(lean)
    patch = Path(__file__).resolve().with_name(f"lean4lean-{args.version}.patch")
    require(sha(patch) == version.patch, "unexpected patch")
    checkout("lean4lean", REPO, root, version.checker)
    if args.version == "424":
        run("level", "git", "fetch", "--depth=1", "origin", LEVEL)
        path = root / "Lean4Lean/Level.lean"
        path.write_bytes(subprocess.check_output(
            ["git", "show", f"{LEVEL}:Lean4Lean/Level.lean"], cwd=root, env=env))
        require(sha(path) == LEVEL_SHA, "unexpected Level.lean")
        report(LEVEL, "upstream fix to Level.lean")
        report(LEVEL_SHA, "Level.lean")
    run("apply", "git", "apply", patch)
    report(version.patch, patch.name)
    [pkg] = json.loads((root / "lake-manifest.json").read_text())["packages"]
    require(pkg["rev"] == version.batteries and pkg["name"] == "batteries", "wrong batteries")
    dest = root / ".lake/packages/batteries"
    dest.mkdir(parents=True)
    checkout("batteries", pkg["url"], dest, pkg["rev"])
    query("git", "remote", "set-url", "origin", pkg["url"], cwd=dest)
    require(not list(root.rglob("*.olean")), "unexpected prebuilt checker")
    build = run("build", "lake", "build", "lean4lean")
    require("PANIC" not in build.read_text(), "inspect build log")
    require(query("git", "rev-parse", "HEAD", cwd=dest) == pkg["rev"], "changed batteries")
    exe = root / ".lake/build/bin/lean4lean"
    report(sha(exe), "checker executable for this run")
    search = query("lake", "env", "printenv", "LEAN_PATH", cwd=project).splitlines()[-1]
    for entry in search.split(":"):
        require((project / entry).resolve().is_relative_to(source), "unexpected search path")
    env.update(LEAN_PATH=search, LEAN4LEAN_TARGET=SOURCE.target)
    log = run("replay", "stdbuf", "-oL", exe, "--fresh", "--verbose", SOURCE.module, cwd=project)
    report(sha(log), log.name)
    for line in census(log):
        report(line)
    check_sources("after")
    report(f"Supplemental Lean4Lean verification succeeded in {monotonic()-started:.1f} s.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--version", choices=VERSIONS, default="424")
    cli.add_argument("--verification", type=Path, required=True)
    cli.add_argument("--work", type=Path, required=True)
    cli.add_argument("--archives", type=Path)
    cli.add_argument("--jobs", type=int, default=4)
    args = cli.parse_args()
    require(args.jobs > 0, "invalid parallelism")
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < 536870912:
        resource.setrlimit(resource.RLIMIT_STACK, (536870912, hard))
    main(args)
