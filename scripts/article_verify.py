"""Check the short position-space restatement on top of a completed clean build.

This is a downstream test. The published proof does not use it. A new export
must preserve the entire preceding solution byte for byte. For Lean 4.37 we
also build a separate problem directly from the unproved article statement.
"""
from __future__ import annotations

import argparse
from contextlib import redirect_stdout
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
from time import monotonic

import export_audit as export
from clean_verify import LEAN, NANODA_DIST, ROOT, require, sha
from model_verify import SOURCE

ARTICLE = "ArticleAudit.article"
BOUND = "ArticleAudit.bounded"


def check(args):
    base = args.verification.resolve(strict=True)
    old = args.version == "424"
    work = args.work.resolve()
    compiler = base / (LEAN if old else NANODA_DIST)
    env = dict(PATH=str(compiler / "bin") + ":/usr/bin:/bin", HOME=str(work / "home"),
               LANG="C.UTF-8", LEAN_NUM_THREADS=str(args.jobs), LAKE_NO_CACHE="true",
               MATHLIB_NO_CACHE_ON_UPDATE="1", GIT_CONFIG_NOSYSTEM="1")
    project = base / "project"
    version = subprocess.check_output(["lean", "--version"], text=True, env=env).strip()
    print(version)
    if old:
        require(export.META["lean"]["githash"] in version, "unexpected proof compiler")
        exporter = base / "lean4export/.lake/build/bin/lean4export"
        args.nanoda = base / NANODA_DIST / "bin/nanoda_bin"
        require(sha(args.nanoda) == export.NANODA_SHA256, "wrong external checker")
    else:
        from lean437_verify import COMMANDS, LEAN as commit
        require(commit in version, "unexpected proof compiler")
        for name, digest in COMMANDS.items():
            require(sha(compiler / "bin" / name) == digest, f"unexpected {name}")
        export.META["lean"] = {"version": "4.37.0", "githash": commit}
        exporter = compiler / "bin/leanexport"

    def verify_manifest():
        subprocess.run(["sha256sum", "--quiet", "--check", base / "sources.sha256"],
                       cwd=project, env=env, check=True)

    verify_manifest()
    exports = base / "exports"
    original = exports / ("proof.ndjson" if old else "all.ndjson")
    digest = sha(original)
    print(digest, original.name)
    print(sha(base / "sources.sha256"), "sources.sha256")
    spec = exports / "spec.ndjson"
    export.prefix(spec, original)
    leanpath = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                       cwd=project, env=env, text=True).strip()
    paths = [Path(p).resolve() for p in leanpath.split(":") if Path(p).is_dir()]
    require(all(p.is_relative_to(base) for p in paths), "unexpected library path")
    local = project / ".lake/build/lib/lean"
    require(local in paths, "missing proof build")
    args.work = work
    source = ROOT / "formal/ArticleAudit.lean"
    filename = source.name

    def compile_export(folder, text, dirs, name, roots):
        folder.mkdir()
        (folder / filename).write_text(text)
        scope = dict(env, LEAN_PATH=os.pathsep.join([str(folder), *map(str, dirs)]))
        start = monotonic()
        with (work / (name + ".log")).open("wb") as output:
            subprocess.run(["lean", filename, "-o", "ArticleAudit.olean"], cwd=folder, env=scope,
                           check=True, stdout=output, stderr=subprocess.STDOUT)
        log = (work / (name + ".log")).read_text()
        require("sorry" not in log and "error:" not in log and "PANIC" not in log, "inspect " + name)
        result = work / (name + ".ndjson")
        with result.open("wb") as out:
            subprocess.run([exporter, "ArticleAudit", "--", *roots], cwd=folder,
                           env=scope, check=True, stdout=out)
        print(f"Compiled and exported {name} in {monotonic()-start:.1f} s")
        export.describe(result)
        return result, log, scope

    text = source.read_text()
    print(sha(source), filename)
    head = [*export.AXIOMS, *SOURCE.definitions]
    if not old:
        # The independent comparison problem imports only the definitions.
        # It cannot see any proof: the project library is off its search path.
        problem = work / "problem"
        problem.mkdir()
        (problem / "Stability").mkdir()
        dirs = [p for p in paths if p != local]
        for mod in ("PhysicalModel", "PhysicalAudit", "PhysicalClosure", "PositionSpec", "TensorSpec"):
            f = f"Stability/{mod}.lean"
            shutil.copyfile(project / f, problem / f)
            subprocess.run(["lean", f, "-o", f[:-5] + ".olean"], cwd=problem, check=True,
                           env=dict(env, LEAN_PATH=os.pathsep.join(map(str, [problem, *dirs]))))
        pre = text[:text.index("private theorem bounded_iff")]
        goal = text[text.index("theorem article :"):].split(" := by", 1)[0]
        challenge = (pre.replace("Stability.TensorAudit", "Stability.TensorSpec") +
                     goal.replace("theorem article", "axiom article") + "\nend ArticleAudit\n")
        claim, _, _ = compile_export(work / "statement", challenge, [problem, *dirs], "claim",
                                     [*head, BOUND, ARTICLE])
        export.prefix(spec, claim)

    extra = [json.loads(line) for line in (exports / "roots.jsonl" if old else
                                            base / "roots.log").read_text().splitlines()]
    roots = [*head, SOURCE.target, *[r["cli"] for r in extra], BOUND, ARTICLE]
    proof, log, scope = compile_export(work / "test", text, paths, "article", roots)
    line = f"'{ARTICLE}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    require(line in log.splitlines(), "incorrect axioms for article test")
    print(line)
    export.prefix(original, proof)
    for name, theorem in [(BOUND, False), (ARTICLE, True)]:
        extra.append({"name": name.split("."), "module": "ArticleAudit", "theorem": theorem})
    count = export.inspect(proof, extra, problem=SOURCE)
    if old:
        export.run_nanoda(args, proof, count, [BOUND, ARTICLE])
        rendered = proof.with_suffix(".pp").read_text()
        require(all(n in rendered for n in (BOUND, ARTICLE)), "incomplete rendering")
        if args.fresh:
            start = monotonic()
            checker = base / "lean4checker/.lake/build/bin/lean4checker"
            print("Starting fresh replay for ArticleAudit and all imports.", flush=True)
            with (work / "fresh.log").open("wb") as output:
                subprocess.run([checker, "--fresh", "--verbose", "ArticleAudit"],
                               cwd=work / "test", env=scope, stdout=output,
                               stderr=subprocess.STDOUT, check=True)
            require((work / "fresh.log").read_text().strip() == "replaying ArticleAudit with --fresh",
                    "inspect fresh checker")
            print(f"Fresh kernel replay succeeded in {monotonic()-start:.1f} s.")
    else:
        for checker in ("con-ron", "con-leche"):
            start = monotonic()
            with (work / (checker + ".log")).open("wb") as output:
                subprocess.run([checker, "--verified", f"--jobs={args.jobs}", "--compare",
                                claim.name, proof.name], cwd=work, env=env, check=True,
                               stdout=output, stderr=subprocess.STDOUT)
            report = (work / (checker + ".log")).read_text()
            require("1 axioms justified by the solution" in report and "(--verified)" in report
                    and f"axiom {ARTICLE} justified by the solution" in report, f"inspect {checker}")
            print(f"{checker} passed in {monotonic()-start:.1f} s.")
            print("\n".join(s for s in report.splitlines() if "justified" in s))
    verify_manifest()
    require(sha(original) == digest and source.read_text() == text, "inputs changed")
    print("Article comparison passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verification", required=True, type=Path)
    parser.add_argument("--version", choices=("424", "437"), default="424")
    parser.add_argument("--work", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--fresh", action="store_true",
                        help="also replay the test and all imports with lean4checker (4.24)")
    args = parser.parse_args()
    require(args.jobs > 0 and (not args.fresh or args.version == "424"), "invalid options")
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < 536870912:
        resource.setrlimit(resource.RLIMIT_STACK, (536870912, hard))
    args.work.mkdir(parents=True, exist_ok=True)
    require(not any(args.work.iterdir()), "use an empty audit directory")
    (args.work / "home").mkdir()
    with (args.work / "report.txt").open("w", buffering=1) as out, redirect_stdout(out):
        check(args)
    print((args.work / "report.txt").read_text(), end="")
