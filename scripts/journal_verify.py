# SPDX-License-Identifier: Apache-2.0
"""Verify the separate journal transcription after the clean proof build.

Only Mathlib and its dependencies are visible when the problem is built.
Export the proof from just one theorem. Its dependencies must contain
the two graph identities, the original proof and all cell theorems.
"""
from __future__ import annotations

import argparse
import os
import resource
import subprocess
from contextlib import redirect_stdout
from pathlib import Path
from time import monotonic

import export_audit as export
from clean_verify import LEAN, NANODA_DIST, ROOT, require, sha

CLAIM = export.Problem("JournalAudit", "JournalAudit.verified", "JournalProblem",
                       ("Journal.Finite", "Journal.Sharp"))
PINS = {
    "424": "cb679e7eca83fbd133e116f1ee12323fb67425592afa3c335d699c7fb5761198",
    "437": "200a386ae9fc38ef72bb4cda1adf76b016e13d7037780c8d65fb3e27f7af9240",
    "JournalProblem": "10c436d3ce080d1609299c0b07e17d32b0509967381893fa7e25af8cf891ac48",
    "JournalAudit": "00018b2c99203fb8b40751fb4999f5e501f44dd7d5a0a8b91973928c1e394a1d",
}
PRINT = (
    CLAIM.target, *CLAIM.definitions, "Journal.Fourier", "Journal.transforms",
    "Journal.Sob", "Journal.tensor", "Journal.w₁", "Journal.w₂", "Journal.anti",
    "Journal.pair", "Journal.regular", "Journal.sector", "Journal.shifted",
    "Journal.atLabel", "Journal.trace", "Journal.potential", "Journal.admissible",
    "Journal.kinetic", "Journal.diagonal", "Journal.off", "Journal.MSForm",
    "Journal.symbol", "Journal.G", "Journal.L", "Journal.relative", "Journal.diag3",
    "Journal.off3", "Journal.CDFMTForm", "Journal.Λ", "Journal.bounded",
    "JournalAudit.regular_iff", "JournalAudit.potential_eq", "JournalAudit.four_eq",
    "JournalAudit.three_eq", "Stability.audited_source_model",
)


def check(args):
    start = monotonic()
    base = args.verification.resolve(strict=True)
    project = base / "project"
    old = args.version == "424"
    tools = base / (LEAN if old else NANODA_DIST) / "bin"
    env = {"PATH": f"{tools}:/usr/bin:/bin", "HOME": str(args.work / "home"),
           "LANG": "C.UTF-8", "LEAN_NUM_THREADS": str(args.jobs), "LAKE_NO_CACHE": "true",
           "MATHLIB_NO_CACHE_ON_UPDATE": "1", "GIT_CONFIG_NOSYSTEM": "1", "GIT_TERMINAL_PROMPT": "0"}

    def query(*cmd):
        return subprocess.check_output(cmd, cwd=project, env=env, text=True).strip()

    print(query("lean", "--version"))
    if old:
        exporter = base / "lean4export/.lake/build/bin/lean4export"
        args.nanoda = base / NANODA_DIST / "bin/nanoda_bin"
        require(sha(args.nanoda) == export.NANODA_SHA256, "wrong external checker")
    else:
        from lean437_verify import COMMANDS, LEAN as commit
        export.META["lean"] = {"version": "4.37.0", "githash": commit}
        for binary, digest in COMMANDS.items():
            require(sha(tools / binary) == digest, f"wrong {binary}")
        exporter = tools / "leanexport"
    require(export.META["lean"]["githash"] in query("lean", "--version"), "wrong compiler")

    def sources():
        manifest = base / "sources.sha256"
        require(sha(manifest) == PINS[args.version], "unexpected proof inputs")
        query("sha256sum", "--quiet", "--check", manifest)
        result = {}
        for mod in (CLAIM.statement, CLAIM.module):
            path = ROOT / "formal" / (mod + ".lean")
            require(sha(path) == PINS[mod], f"review the source of {mod}")
            result[mod] = path.read_text()
        return result

    texts = sources()
    for key in (args.version, CLAIM.statement, CLAIM.module):
        print(PINS[key], key + ".lean" if not key.isnumeric() else "sources.sha256")
    imports = [s for s in texts[CLAIM.statement].splitlines() if s.startswith("import ")]
    require(imports and all(s.startswith("import Mathlib.") for s in imports),
            "the transcription must be independent of the project")
    paths = [Path(x).resolve() for x in query("lake", "env", "printenv", "LEAN_PATH").split(":")
             if Path(x).is_dir()]
    local = project / ".lake/build/lib/lean"
    require(local in paths, "missing proof directory")
    libs = [p for p in paths if p != local]
    require(libs and all(p.is_relative_to(project / ".lake/packages") or
                         p.is_relative_to(tools.parent) for p in libs), "unexpected library path")

    def compile_module(directory, module, text, dirs):
        directory.mkdir(exist_ok=True)
        name = module + ".lean"
        (directory / name).write_text(text)
        scope = dict(env, LEAN_PATH=os.pathsep.join(map(str, [directory, *dirs])))
        output = directory / (module + ".log")
        with output.open("wb") as log:
            status = subprocess.run(["lean", name, "-o", module + ".olean"], cwd=directory,
                                    env=scope, stdout=log, stderr=subprocess.STDOUT, check=False)
        status.check_returncode()
        log = output.read_text()
        require("sorry" not in log and "error:" not in log and "PANIC" not in log, f"inspect {output}")
        print("Compiled", name, "in", directory.name)
        return scope, log

    head = [*export.AXIOMS, *CLAIM.definitions]
    roots = [*head, CLAIM.target]

    def dump(directory, scope, module, names, filename):
        file = args.work / filename
        with file.open("xb") as f:
            subprocess.run([exporter, module, "--", *names], stdout=f, cwd=directory,
                           env=scope, check=True)
        export.describe(file)
        return file

    def obligation(directory, name):
        mod = "Question"
        source = f"import {CLAIM.statement}\naxiom {CLAIM.target} : {CLAIM.description}\n"
        scope, _ = compile_module(directory, mod, source, libs)
        return dump(directory, scope, mod, roots, name)

    problem = args.work / "problem"
    library, _ = compile_module(problem, CLAIM.statement, texts[CLAIM.statement], libs)
    spec = dump(problem, library, CLAIM.statement, head, "journal-spec.ndjson")
    export.inspect(spec, target=False, problem=CLAIM)
    guard = {spec: sha(spec)}
    if not old:
        question = obligation(problem, "question.ndjson")
        export.prefix(spec, question)
        guard[question] = sha(question)
    # Only the standalone problem object, never Question.olean, is added
    # to the solution's search path.
    proofdir = args.work / "solution"
    proofdir.mkdir()
    object_file = CLAIM.statement + ".olean"
    (proofdir / object_file).write_bytes((problem / object_file).read_bytes())
    scope, log = compile_module(proofdir, CLAIM.module, texts[CLAIM.module], paths)
    expected = f"'{CLAIM.target}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    require(expected in log.splitlines(), "wrong axioms")
    print(log.strip())
    proof = dump(proofdir, scope, CLAIM.module, roots, "journal-proof.ndjson")
    export.prefix(spec, proof)
    guard[proof] = sha(proof)
    # These names are checked in the export, never requested as extra roots.
    items = [{"name": n.split("."), "module": ("Stability.TensorAudit" if n.startswith("Stability.")
              else "JournalAudit" if n.startswith("JournalAudit.") else "JournalProblem"),
              "theorem": not n.startswith("Journal.")} for n in PRINT]
    count = export.inspect(proof, items, problem=CLAIM)
    print("Single proof root reaches both graph identities and Stability.audited_source_model.")

    if old:
        export.run_nanoda(args, proof, count, PRINT)
        rendered = proof.with_suffix(".pp")
        export.describe(rendered)
        contents = rendered.read_text()
        require(all(name in contents for name in PRINT), "missing declaration rendering")
        if args.fresh:
            print("Starting fresh replay of JournalAudit including all imports.")
            checker = base / "lean4checker/.lake/build/bin/lean4checker"
            path = args.work / "fresh.log"
            with path.open("wb") as output:
                subprocess.run([checker, "--fresh", "--verbose", CLAIM.module],
                               cwd=proofdir, env=scope, check=True,
                               stdout=output, stderr=subprocess.STDOUT)
            require(path.read_text().strip() == "replaying JournalAudit with --fresh",
                    "unexpected fresh replay output")
            print("Fresh kernel replay succeeded.")
    else:
        def compare(challenge, negative):
            for tool in ("con-ron", "con-leche"):
                label = tool + ("-negative" if negative else "")
                path = args.work / (label + ".log")
                print("Running", label)
                with path.open("wb") as output:
                    res = subprocess.run([tool, "--verified", f"--jobs={args.jobs}",
                                          "--compare", challenge.name, proof.name],
                                         cwd=args.work, env=env, stdout=output,
                                         stderr=subprocess.STDOUT, check=False)
                msg = path.read_text()
                if negative:
                    failure = next((s for s in reversed(msg.splitlines()) if CLAIM.target in s), "")
                    require(res.returncode == 1 and "(--verified)" in failure and
                            "not justified" in failure and "Journal." in failure,
                            f"check rejection in {path}")
                    print(failure)
                else:
                    require(res.returncode == 0 and "(--verified)" in msg and
                            f"axiom {CLAIM.target} justified by the solution" in msg,
                            f"check result in {path}")
                    print("\n".join(s for s in msg.splitlines() if "justified" in s))

        compare(question, False)
        if args.control:
            changed = args.work / "positive-disjoint"
            text = texts[CLAIM.statement]
            pattern = "let Φ₃ := -(∫ p, off m μ (C ξ) true true p)"
            require(text.count(pattern) == 1, "unexpected disjoint sign")
            modified = text.replace(pattern, pattern.replace(":= -", ":= "))
            print("Control removes the minus sign of MS (2.9) only in the separate problem.")
            compile_module(changed, CLAIM.statement, modified, libs)
            wrong = obligation(changed, "different-sign.ndjson")
            require(sha(question) != sha(wrong), "control did not alter the question")
            compare(wrong, True)
            print("Both comparators rejected the changed disjoint exchange.")
    require(sources() == texts and all(sha(p) == h for p, h in guard.items()), "inputs changed")
    print(f"Standalone journal verification succeeded in {monotonic()-start:.1f} s.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verification", required=True, type=Path)
    cli.add_argument("--work", required=True, type=Path)
    cli.add_argument("--jobs", type=int, default=4)
    cli.add_argument("--version", choices=["424", "437"], default="424")
    cli.add_argument("--control", action="store_true", help="also change the disjoint sign (4.37)")
    cli.add_argument("--fresh", action="store_true", help="also replay with lean4checker (4.24)")
    args = cli.parse_args()
    require(args.jobs > 0 and not (args.control and args.version != "437") and
            not (args.fresh and args.version != "424"), "invalid options")
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < 536870912:
        resource.setrlimit(resource.RLIMIT_STACK, (536870912, hard))
    args.work = args.work.resolve()
    args.work.mkdir(parents=True, exist_ok=True)
    require(not any(args.work.iterdir()), "use an empty work directory")
    (args.work / "home").mkdir()
    report = args.work / "report.txt"
    with report.open("w", buffering=1) as out, redirect_stdout(out):
        check(args)
    print(report.read_text(), end="")
