"""Inspect Lean 4.24 proof exports and run an independent Rust kernel.

Run 'seal' before adding any of the solution to an otherwise empty Lean
project with Stability.PhysicalModel and Stability.PhysicalAudit. Run
'check' after compiling the solution. No third-party Python modules.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import resource
import subprocess
import sys

AXIOMS = ("propext", "Classical.choice", "Quot.sound")


@dataclass(frozen=True)
class Problem:
    module: str
    target: str
    statement: str
    definitions: tuple[str, ...]

    @property
    def description(self):
        s = self.definitions[0]
        for name in self.definitions[1:]:
            s = f"({s} ∧ {name})"
        return s

    @property
    def goal(self):
        """The canonical syntax tree and its partial and full applications."""
        args = [tuple(name.split(".")) for name in self.definitions]
        result = args[0]
        applications = set()
        for a in args[1:]:
            part = (NAME_AND, result)
            result = (part, a)
            applications.update((part, result))
        return result, applications


BASIC = Problem("Stability.ModelWellDefined", "Stability.audited_threshold",
                "Stability.PhysicalAudit", ("Contact.WellDefined", "Contact.Threshold"))
CLOSURE = Problem("Stability.ModelClosure", "Stability.audited_physical_result",
                  "Stability.PhysicalClosure", (*BASIC.definitions, "Contact.ClosureAtThreshold"))

META = {
    "exporter": {"name": "lean4export", "version": "3.1.0"},
    "format": {"version": "3.1.0"},
    "lean": {"githash": "797c613eb9b6d4ec95db23e3e00af9ac6657f24b", "version": "4.24.0"},
}
NANODA_SHA256 = "5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe"
NAME_AND = ("And",)
BLOCK = 1024 * 1024


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    d = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(BLOCK), b""):
            d.update(block)
    return d.hexdigest()


def describe(path):
    print(f"{sha(path)}  {path.name}  ({path.stat().st_size} bytes)", flush=True)


def prefix(expected, actual):
    with expected.open("rb") as a, actual.open("rb") as b:
        size = 0
        while part := a.read(BLOCK):
            other = b.read(len(part))
            if other != part:
                i = next((k for k, (p, q) in enumerate(zip(part, other)) if p != q), len(other))
                raise ValueError(f"changed prefix at byte {size + i} of {expected.name}")
            size += len(part)
    require(size > 0, "empty reference export")
    print(f"Exact prefix of {actual.name} matches {expected.name} ({size} bytes).", flush=True)


def declarations(obj):
    for kind, info in obj.items():
        if kind == "inductive":
            for field in ("types", "ctors", "recs"):
                for val in info[field]:
                    yield field, val
        elif kind in {"def", "thm", "opaque", "quot", "axiom"}:
            yield kind, info
        else:
            raise ValueError(f"unknown declaration kind {kind}")


def inspect(path, expected=(), target=True, problem=BASIC):
    """Check identity and coverage. Nanoda checks typing and reductions.

    Keep raw name components so that an escaped name containing a dot or
    a numeric component cannot impersonate a different declaration.
    Only expressions needed to recognize the goal are retained.
    """
    goal, apps = problem.goal
    definition_names = {tuple(n.split(".")) for n in problem.definitions}
    recognized = {NAME_AND, *definition_names}
    target_name = tuple(problem.target.split("."))
    names = [()]
    seen_names = {()}
    expected = list(expected)
    tags = {}
    decls = {}
    exp_count = 0
    levels = 1
    with path.open("rb") as f:
        require(json.loads(next(f)) == {"meta": META}, "unexpected exporter or toolchain")
        for line in f:
            obj = json.loads(line)
            if "in" in obj:
                require(obj["in"] == len(names), "invalid name index")
                s = obj.get("str")
                k, val = ("str", s) if s is not None else ("i", obj["num"])
                name = (*names[val["pre"]], val[k])
                require(name not in seen_names, "duplicate name entry")
                names.append(name)
                seen_names.add(name)
            elif "il" in obj:
                require(obj["il"] == levels, "invalid level index")
                levels += 1
            elif "ie" in obj:
                i = obj["ie"]
                require(i == exp_count, "invalid expression index")
                exp_count += 1
                if "const" in obj:
                    entry = obj["const"]
                    name = names[entry["name"]]
                    if not entry["us"] and name in recognized:
                        tags[i] = name
                elif "app" in obj:
                    entry = obj["app"]
                    fn = tags.get(entry["fn"])
                    if fn is not None:
                        pair = (fn, tags.get(entry["arg"]))
                        if pair in apps:
                            tags[i] = pair
            else:
                for kind, info in declarations(obj):
                    name = names[info["name"]]
                    require(name not in decls, f"duplicate declaration {name}")
                    require(not info.get("isUnsafe"), f"unsafe constant {name}")
                    require(info.get("safety", "safe") == "safe", f"partial or unsafe {name}")
                    if name == target_name:
                        require(kind == "thm" and not info["levelParams"], "bad goal declaration")
                        require(tags.get(info["type"]) == goal, "wrong theorem type")
                    decls[name] = kind
    axs = {k for k, v in decls.items() if v == "axiom"}
    require(axs == {tuple(a.split(".")) for a in AXIOMS}, f"wrong axioms {axs}")
    for k in definition_names:
        require(decls.get(k) == "def", f"missing definition {k}")
    if target:
        require(decls.get(target_name) == "thm", "missing target")
        for side, n in (("heavy", 150), ("light", 445)):
            cells = {("Stability", f"cell_{side}_{i:03d}") for i in range(n)}
            found = {k for k, v in decls.items() if v == "thm" and len(k) == 2 and
                     k[0] == "Stability" and str(k[1]).startswith(f"cell_{side}_")}
            require(found == cells, f"unexpected {side} certificate coverage")
        print(f"Exact theorem type {problem.target} : {problem.description}")
        print("Found all 150 heavy and 445 light kernel certificates.")
    else:
        require(not any(n[0] == "Stability" for n in decls), "solution found in problem")
        require(not expected, "no project roots expected at sealing")
    for r in expected:
        name = tuple(r["name"])
        require(name in decls, f"missing project constant {name}")
        require((decls[name] == "thm") == r["theorem"], f"wrong constant kind {name}")
    if expected:
        print(f"Covered {len(expected)} requested project constants from "
              f"{len({r['module'] for r in expected})} modules.")
    print(f"{path.name} has {exp_count} expressions and {len(decls)} declarations.")
    print(f"Declaration counts {dict(sorted(Counter(decls.values()).items()))}")
    print("Axioms", *AXIOMS, flush=True)
    return len(decls)


def lean_output(project, cmd, dest):
    print(f"Writing {dest.name}", flush=True)
    with dest.open("wb") as f:
        subprocess.run(["lake", "env", *cmd], cwd=project, stdout=f, check=True)
    require(dest.stat().st_size > 0, f"empty {dest.name}")


def export(args, key, module, roots):
    path = args.work / f"{key}.ndjson"
    lean_output(args.formal, [args.exporter, module, "--", *roots], path)
    describe(path)
    return path


def run_nanoda(args, path, count=None, pp=(), fail=None):
    cfg = {
        "export_file_path": path.name,
        "num_threads": args.jobs,
        "stack_size_bytes": 536870912,
        "permitted_axioms": list(AXIOMS),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_output_path": path.with_suffix(".pp").name,
        "pp_declars": list(pp),
        "print_success_message": True,
    }
    path.with_suffix(".pp").write_text("")
    config = path.with_suffix(".json")
    config.write_text(json.dumps(cfg, indent=2) + "\n")
    describe(config)
    print(f"Running Nanoda on {path.name}", flush=True)
    result = subprocess.run([args.nanoda, config.name], cwd=args.work, capture_output=True, text=True)
    path.with_suffix(".stdout").write_text(result.stdout)
    path.with_suffix(".stderr").write_text(result.stderr)
    combined = result.stdout + result.stderr
    if fail:
        require(result.returncode > 0 and re.search(fail, combined, flags=re.I | re.S),
                f"negative control did not fail as expected\n{combined[:800]}")
        print(f"Rejected {path.name} as expected (exit {result.returncode}).", flush=True)
        return
    require(result.returncode == 0, f"Nanoda failed\n{combined[:1000]}")
    matched = re.fullmatch(r"Checked ([0-9]+) declarations with no errors", result.stdout.strip())
    require(matched and not result.stderr, f"unexpected checker output\n{combined[:1000]}")
    if count is not None:
        require(int(matched[1]) == count, "Nanoda count differs from the independent census")
    print(result.stdout.strip(), flush=True)


def controls(args):
    """Keep negative controls tiny so they can run before a long check."""
    sample = export(args, "sample", args.module, ["Stability.cell_heavy_000"])
    run_nanoda(args, sample)
    data = sample.read_bytes().splitlines(keepends=True)
    top = json.loads(data[-1])["thm"]
    bad = args.work / "bad-proof.ndjson"
    forbidden = args.work / "bad-axiom.ndjson"
    raw = b"".join(data[:-1])
    bad.write_bytes(raw + json.dumps({"thm": dict(top, value=top["type"])}).encode() + b"\n")
    ax = {k: top[k] for k in ("name", "type", "levelParams")}
    forbidden.write_bytes(raw + json.dumps({"axiom": dict(ax, isUnsafe=False)}).encode() + b"\n")
    run_nanoda(args, bad, fail=r"assertion failed: self\.def_eq\(u, v\)")
    run_nanoda(args, forbidden, fail=r'unpermitted axiom "Stability\.cell_heavy_000"')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=("seal", "check", "probe", "inspect"))
    ap.add_argument("--formal", type=Path, default=Path(__file__).resolve().parents[1] / "formal")
    ap.add_argument("--work", type=Path, required=True)
    ap.add_argument("--exporter", type=Path)
    ap.add_argument("--nanoda", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--module")
    ap.add_argument("--closure", action="store_true",
                    help="check the joint threshold and physical closure result")
    ap.add_argument("--every", action="store_true", help="include all safe project constants")
    args = ap.parse_args()
    problem = CLOSURE if args.closure else BASIC
    if args.module is None:
        args.module = problem.module
    for attr in ("work", "formal", "exporter", "nanoda"):
        if p := getattr(args, attr):
            setattr(args, attr, p.resolve())
    args.work.mkdir(exist_ok=True, parents=True)
    require(args.jobs >= 1, "invalid parallelism")
    if args.action != "inspect":
        require(args.exporter is not None, "specify --exporter")
    if args.action in ("probe", "check"):
        require(args.nanoda and sha(args.nanoda) == NANODA_SHA256, "unexpected Nanoda binary")
        print("Independent checker", NANODA_SHA256, flush=True)
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        target = 536870912
        if soft != resource.RLIM_INFINITY and soft < target:
            resource.setrlimit(resource.RLIMIT_STACK, (target, hard))
    if args.action == "probe":
        controls(args)
        return
    kernel = args.work / "kernel.ndjson"
    spec = args.work / "spec.ndjson"
    proof = args.work / "proof.ndjson"
    roots = args.work / "roots.jsonl"
    if args.action == "seal":
        require(not spec.exists() and not kernel.exists(), "use an empty directory to seal")
        export(args, "kernel", "Init", AXIOMS)
        export(args, "spec", problem.statement, [*AXIOMS, *problem.definitions])
        prefix(kernel, spec)
        inspect(spec, target=False, problem=problem)
        return
    describe(kernel)
    describe(spec)
    prefix(kernel, spec)
    if args.every and args.action == "check":
        lean_output(args.formal, ["lean", "--run", "ExportRoots.lean", args.module], roots)
    extra = [json.loads(line) for line in roots.read_text().splitlines()] if args.every else []
    if args.every:
        require(any(r["cli"] == problem.target for r in extra), "root list omits target")
        require(len({r["cli"] for r in extra}) == len(extra), "duplicate export root")
    if args.action == "check":
        export(args, "proof", args.module, [*AXIOMS, *problem.definitions,
               problem.target, *(r["cli"] for r in extra)])
    else:
        describe(proof)
    prefix(spec, proof)
    count = inspect(proof, extra, problem=problem)
    if args.action == "check":
        pretty = (problem.target, *problem.definitions, "Contact.trimerScore", "Contact.stable",
                  "Contact.form4", "Contact.form3", "Contact.energy4", "Contact.energy3")
        if args.closure:
            pretty += ("Contact.closureLaw", "Contact.realizes", "Contact.associated",
                       "Contact.differences", "Contact.closable", "Contact.completed",
                       "Contact.formComplete")
        run_nanoda(args, proof, count, pretty)
        describe(proof.with_suffix(".pp"))
    print("Export audit passed.", flush=True)


if __name__ == "__main__":
    sys.exit(main())
