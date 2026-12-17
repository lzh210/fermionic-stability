"""Negative controls for the 4.37 export comparators, run after lean437_verify.py.

The changed problem is built without any proof module on its search path.
All edits are confined to a new, empty work directory.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
from time import monotonic

from export_audit import AXIOMS, prefix, require, sha
from lean437_verify import COMMANDS, NANODA_DIST
from model_verify import SOURCE


def change_proof(src: Path, dst: Path):
    """Keep the target type and substitute the type itself for the proof term."""
    with src.open("rb") as f:
        f.seek(-8192, os.SEEK_END)
        final = f.read().splitlines(keepends=True)[-1]
    item = json.loads(final)
    thm = item["thm"]
    require(thm["value"] != thm["type"], "unexpected proof")
    require(thm["all"] == [thm["name"]], "unexpected final declaration")
    thm["value"] = thm["type"]
    with src.open("rb") as f, dst.open("xb") as out:
        shutil.copyfileobj(f, out, 1 << 20)
        out.seek(-len(final), os.SEEK_END)
        out.truncate()
        out.write(json.dumps(item, separators=(",", ":"), sort_keys=True).encode() + b"\n")


def check(args):
    base = args.verification.resolve(strict=True)
    scripts = base / NANODA_DIST / "bin"
    project, exports = base / "project", base / "exports"
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    require(not any(work.iterdir()), "use an empty control directory")
    (work / "home").mkdir()
    for name, digest in COMMANDS.items():
        require(sha(scripts / name) == digest, f"unexpected {name}")
    env = dict(PATH=f"{scripts}:/usr/bin:/bin", HOME=str(work / "home"), LANG="C.UTF-8",
               LEAN_NUM_THREADS=str(args.jobs), LAKE_NO_CACHE="true",
               MATHLIB_NO_CACHE_ON_UPDATE="1", GIT_CONFIG_NOSYSTEM="1")
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                    cwd=project, env=env, text=True).strip().split(":")
    local = project / ".lake/build/lib/lean"
    require(str(local) in paths, "missing project path")
    paths = [Path(x).resolve(strict=True) for x in paths if x != str(local) and Path(x).is_dir()]
    require(all(p.is_relative_to(project / ".lake/packages") or
                p.is_relative_to(base / NANODA_DIST) for p in paths), "unexpected search path")
    env["LEAN_PATH"] = ":".join(map(str, [work, *paths]))

    def report(*args):
        print(*args, flush=True)
        with (work / "report.txt").open("a") as log:
            print(*args, file=log)

    challenge, proof, full = [exports / f"{n}.ndjson" for n in ("challenge", "proof", "all")]
    guard = {p: sha(p) for p in (challenge, proof, full)}
    for path, digest in guard.items():
        report(digest, path.name)
    prefix(proof, full)
    (work / "Stability").mkdir()
    old = "(stable (form4 w m μ γ) ↔ 1/α ≤ m ∧ m ≤ α)"
    new = old.replace("m ≤ α", "m < α")
    for mod in ("PhysicalModel", "PhysicalAudit", "PhysicalClosure", "PositionSpec", "TensorSpec"):
        filename = f"Stability/{mod}.lean"
        text = (project / filename).read_text()
        if mod == "PhysicalModel":
            require(text.count(old) == 1, "unexpected model statement")
            text = text.replace(old, new)
            report("Changed one endpoint in the control copy of Contact.Threshold.")
            report("Original", old)
            report("Changed ", new)
        (work / filename).write_text(text)
        subprocess.run(["lean", filename, "-o", filename[:-5] + ".olean"],
                       cwd=work, env=env, check=True)
    goal = "ExternalStatement.lean"
    shutil.copyfile(project / goal, work / goal)
    subprocess.run(["lean", goal, "-o", "ExternalStatement.olean"], cwd=work, env=env, check=True)
    changed = work / "strict-endpoint.ndjson"
    with changed.open("xb") as out:
        subprocess.run(["leanexport", "ExternalStatement", "--", *AXIOMS, *SOURCE.definitions,
                        SOURCE.target], cwd=work, env=env, stdout=out, check=True)
    require(sha(changed) != guard[challenge], "unchanged modified challenge")
    invalid = work / "ill-typed.ndjson"
    change_proof(proof, invalid)
    report("Replaced the proof of the final theorem by its own type in a separate control.")
    for path in (changed, invalid):
        report(sha(path), path.name)
    for checker in ("con-ron", "con-leche"):
        for test, problem, solution in (("strict", changed, full), ("ill-typed", challenge, invalid)):
            name = checker + "-" + test
            print("Running", name, flush=True)
            start = monotonic()
            with (work / f"{name}.log").open("wb") as out:
                res = subprocess.run([checker, "--verified", f"--jobs={args.jobs}",
                                      "--compare", problem, solution],
                                     cwd=work, env=env, stdout=out, stderr=subprocess.STDOUT)
            log = (work / f"{name}.log").read_text()
            report(name, "exit", res.returncode, f"after {monotonic()-start:.1f} s")
            failure = next((s for s in reversed(log.splitlines()) if SOURCE.target in s), "")
            report(failure.replace(str(work) + "/", "").replace(str(exports) + "/", "exports/"))
            require(res.returncode == 1, "expected rejection of invalid declaration")
            expected = "Contact.Threshold" if test == "strict" else "type mismatch"
            require(SOURCE.target in failure and expected in failure and "(--verified)" in failure,
                    "inspect the rejection")
    require(all(sha(p) == h for p, h in guard.items()), "modified verification files")
    report("Both external comparators rejected both controls.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--verification", required=True, type=Path)
    ap.add_argument("--work", required=True, type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    require(args.jobs > 0, "invalid number of jobs")
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < 536870912:
        resource.setrlimit(resource.RLIMIT_STACK, (536870912, hard))
    check(args)
