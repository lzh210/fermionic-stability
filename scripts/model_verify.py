"""Reproduce the physical threshold, including the position and tensor audits.

Run from the extracted source distribution. The strict run starts with the
five statement modules. It does not use installed Lean or prebuilt Mathlib.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import platform
import resource
import sys
from time import monotonic

# Also work in a child interpreter with the -I flag and an isolated HOME.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import export_audit as export  # noqa: E402
from clean_verify import Build, collect, require, sha  # noqa: E402

EXTRA_INPUTS = {
    "Stability/PositionSpec.lean": "111c38e45da09aa9bb9a54cf14d787fc9444f3fb3adeb86d55bcd4ab0eb0d736",
    "Stability/TensorSpec.lean": "ba0917200c53458de0fce3cd30cb29e366ef84ffdb4a0990fe2928be42410078",
}
SOURCE = export.Problem(
    "Stability.TensorAudit", "Stability.audited_source_model", "Stability.TensorSpec",
    (*export.CLOSURE.definitions, "Contact.FourierEquivalence", "Contact.TensorEquivalence"),
)
PRINTERS = {
    "PhysicalAudit": export.BASIC.target,
    "PhysicalClosureAudit": export.CLOSURE.target,
    "PositionAudit": "Stability.audited_position",
    "TensorAudit": SOURCE.target,
}
AUXILIARIES = ("DependencyAudit.lean", "ModelDependencies.lean", "ExportRoots.lean")
PRINT = (
    SOURCE.target, *SOURCE.definitions, "Contact.trimerScore", "Contact.critical",
    "Contact.stable", "Contact.lower", "Contact.collapse", "Contact.form4", "Contact.form3",
    "Contact.energy4", "Contact.energy3", "Contact.charge4", "Contact.inputs4", "Contact.inputs3",
    "Contact.fermion4", "Contact.fermion3", "Contact.free4", "Contact.free3",
    "Contact.c11", "Contact.c12", "Contact.c21", "Contact.c22",
    "Contact.split4", "Contact.regular3", "Contact.kinetic4",
    "Contact.diagonal4", "Contact.exchange4", "Contact.diagonal3", "Contact.exchange3",
    "Contact.weight", "Contact.validity4", "Contact.validity3", "Contact.properForm",
    "Contact.closureLaw", "Contact.realizes", "Contact.associated",
    "Contact.differences", "Contact.closable", "Contact.completed", "Contact.formComplete",
    "Contact.unitaryFourier", "Contact.position4", "Contact.position3", "Contact.equivalent",
    "Contact.coordinates", "Contact.bessel", "Contact.simpleTensor", "Contact.tensorSpace",
    "Contact.oneWeight", "Contact.twoWeight", "Contact.bothWeight",
)


def export_phase(args):
    """Use the pinned lean4export and check against the statement built first."""
    require(args.formal and args.exporter and args.nanoda, "missing paths")
    require(sha(args.nanoda) == export.NANODA_SHA256, "unexpected Nanoda binary")
    for k in ("work", "formal", "nanoda", "exporter"):
        setattr(args, k, getattr(args, k).resolve())
    args.work.mkdir(exist_ok=True, parents=True)
    kernel, spec = (args.work / f"{x}.ndjson" for x in ("kernel", "spec"))
    head = [*export.AXIOMS, *SOURCE.definitions]
    if args.phase == "seal":
        require(not any(args.work.iterdir()), "the export directory should be empty")
        export.export(args, "kernel", "Init", export.AXIOMS)
        export.export(args, "spec", SOURCE.statement, head)
        export.prefix(kernel, spec)
        export.inspect(spec, target=False, problem=SOURCE)
        return
    if args.phase == "probe":
        export.controls(args)
        return
    export.describe(kernel)
    export.describe(spec)
    export.prefix(kernel, spec)
    roots = args.work / "roots.jsonl"
    export.lean_output(args.formal, ["lean", "--run", "ExportRoots.lean", args.module], roots)
    extra = [json.loads(line) for line in roots.read_text().splitlines()]
    names = [r["cli"] for r in extra]
    require(set(PRINTERS.values()) <= set(names), "missing theorem")
    require(len(names) == len(set(names)), "duplicate CLI name")
    require(set(PRINT[1:]) <= set(names), "missing definition")
    proof = export.export(args, "proof", args.module, [*head, SOURCE.target, *names])
    export.prefix(spec, proof)
    count = export.inspect(proof, extra, problem=SOURCE)
    export.run_nanoda(args, proof, count, PRINT)
    pp = proof.with_suffix(".pp")
    export.describe(pp)
    text = pp.read_text()
    for name in PRINT:
        require(name in text, f"checker did not print {name}")
    print("Model export audit passed.")


class ModelBuild(Build):
    def __init__(self, args):
        super().__init__(args)
        self.problem = SOURCE
        self.inputs.update(EXTRA_INPUTS)

    def export_check(self, action):
        log = self.run(action, sys.executable, "-I", Path(__file__).resolve(),
                       "--phase", action, "--module", self.module, "--formal", self.project,
                       "--work", self.root / "exports", "--exporter", self.binaries["lean4export"],
                       "--nanoda", self.nanoda, "--jobs", self.jobs)
        self.report(log.read_text().strip())

    def verify(self):
        for name in self.inputs:
            self.copy(name)
        self.check_inputs()
        spec = set(collect(SOURCE.statement, self.project))
        require(spec == {s for s in self.inputs if s.endswith(".lean")}, "non-standalone problem")
        log = self.run("problem", "lake", "build", SOURCE.statement)
        self.report(log.read_text().splitlines()[-1])
        self.export_check("seal")
        guard = {x: sha(self.root / "exports" / f"{x}.ndjson") for x in ("kernel", "spec")}
        self.check_inputs()
        for name in [*collect(self.module, self.sources), *AUXILIARIES,
                     *(s + ".lean" for s in PRINTERS)]:
            self.copy(name)
        hashes = self.root / "sources.sha256"
        hashes.write_text("".join(f"{h}  {s}\n" for s, h in sorted(self.checksums.items())))
        self.report(sha(hashes), hashes.name, f"({len(self.checksums)} files)")
        log = self.run("solution", "lake", "build", self.module)
        text = log.read_text()
        self.report(text.splitlines()[-1])
        require("declaration uses 'sorry'" not in text, "incomplete proof")
        for name, target in PRINTERS.items():
            printed = self.run(name, "lake", "env", "lean", name + ".lean").read_text()
            line = f"'{target}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            require(line in printed.splitlines(), "unexpected theorem axioms")
            self.report(line)
        self.run("visitor", "lake", "env", "lean", "DependencyAudit.lean",
                 "-o", ".lake/build/lib/lean/DependencyAudit.olean")
        dep = self.run("dependencies", "lake", "env", "lean", "ModelDependencies.lean")
        require(dep.read_text().strip().endswith("Model dependency audit passed."),
                "incomplete dependency report")
        self.report(dep.read_text().strip())
        self.export_check("probe")
        self.export_check("check")
        for x, digest in guard.items():
            require(sha(self.root / "exports" / f"{x}.ndjson") == digest, "changed problem export")
        self.check_inputs()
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
        self.report(f"Clean physical model verification succeeded in {monotonic()-self.start:.1f} s.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", required=True, type=Path)
    ap.add_argument("--archives", type=Path)
    ap.add_argument("--module", choices=(SOURCE.module, "Stability"), default=SOURCE.module)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--phase", choices=("seal", "probe", "check"))
    ap.add_argument("--formal", type=Path)
    ap.add_argument("--exporter", type=Path)
    ap.add_argument("--nanoda", type=Path)
    args = ap.parse_args()
    require(platform.system() == "Linux" and platform.machine() == "x86_64",
            "Linux x86_64 required")
    require(args.jobs > 0, "invalid parallelism")
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < 536870912:
        resource.setrlimit(resource.RLIMIT_STACK, (536870912, hard))
    if args.phase:
        export_phase(args)
    else:
        build = ModelBuild(args)
        build.setup()
        build.verify()

