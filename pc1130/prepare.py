# SPDX-License-Identifier: Apache-2.0
"""Assemble a private check from an authorized PC-1130 input and our proofs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
INPUT = "4229da59f931f954e1d5a37b3cbd7eab5cbbbc62fa3f06df592639f81769d909"
JOURNAL_SHA = "8bd266ee2456e03c699bfb99d5b869d5d68b4870453af886f9ee9ff72ff7f068"
FLAT = "21583f35d0c86178ddbbb7d522e8763228d0998e155d1d393f12283032a4f0ba"
TARGET = "stability_of_fermi_mixture"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
SHARED = ["source_score", "mass_test", "window_iff", "reassociate_preserves",
          "exchange_eq", "form_eq", "domain_iff"]
JOURNAL = ["form_eq_msT", "terms_integrable", "all_charges_iff_unitary",
           "all_charges_iff_journal", "all_charges_iff_window"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def flatten(dest):
    # Only the project's own sources are patched. No changes to the local input.
    port = dest / "port"
    shutil.copytree(REPO / "formal/Stability", port / "Stability",
                    ignore=shutil.ignore_patterns(".*", "*.olean"))
    for name in ("lean437.patch", "lean437-model.patch"):
        subprocess.run(["patch", "--batch", "--fuzz=0", "-s", "-p1",
                        "-i", REPO / "scripts" / name], cwd=port, check=True)
    modules = {}

    def visit(name):
        if name in modules:
            return
        source = (port / "Stability" / (name + ".lean")).read_text(encoding="utf8")
        for dep in re.findall(r"^import Stability\.(\w+)", source, re.M):
            visit(dep)
        source = re.sub(r"^import [^\n]+\n", "", source, flags=re.M)
        source = source.replace("set_option Elab.async false", "")
        modules[name] = "\nsection\n-- Module: " + name + "\n" + source.strip() + "\nend\n"

    visit("MSSharp")
    require(len(modules) == 206, "unexpected closure of MSSharp")
    return "\n".join(modules.values()).encode() + b"\n"


def prepare(mode, path, dest):
    source = path.read_bytes()
    require(digest(source) == INPUT, "wrong Challenge.lean, see README for pinned revision")
    require(not dest.is_relative_to(REPO), "keep all generated files outside the checkout")
    dest.mkdir(mode=0o700, parents=True, exist_ok=False)
    # Byte offsets refer exclusively to the hash-checked input. Keep definitions
    # and target (including its binder order) intact. Name its anonymous integrand
    # locally so that we can separately prove absolute integrability.
    definitions, signature = source[:2202], source[2202:2498]
    integrand = source[1767:2083].replace(b"\n  ", b"\n")
    template = (HERE / "Bridge.lean.in").read_bytes()
    require(template.count(b"-- @local-integrand@") == 1, "bad proof template")
    bridge = template.replace(b"-- @local-integrand@", integrand)
    imports = body = b""
    roots = SHARED.copy()
    if mode == "journal":
        imports = b"import JournalAudit\n"
        for name in ("JournalProblem.lean", "JournalAudit.lean"):
            shutil.copyfile(REPO / "formal" / name, dest / name)
        bridge += b"\n" + (HERE / "Journal.lean.inc").read_bytes()
        proof = ("by\n  exact (PC1130Proof.all_charges_iff_window "
                 "⟨m, μ, hm.1, hμ⟩).mpr hm ξ hξ\n").encode()
        roots.extend(JOURNAL)
    else:
        body = flatten(dest)
        proof = (HERE / "Standalone.lean.inc").read_bytes()
    solution = (imports + definitions + body + bridge +
                b"\n\nend\nend PC1130Proof\n\n\n" + signature + proof)
    require(solution.startswith(imports + definitions) and solution.count(signature) == 1
            and solution.endswith(signature + proof), "input drift")
    require(not re.search(rb"\b(sorry|sorryAx|admit|axiom|native_decide)\b", solution),
            "unexpected proof shortcut")
    names = [TARGET] + ["PC1130Proof." + name for name in roots]
    if mode == "standalone":
        require(digest(solution) == FLAT, "single-file proof digest mismatch")
        config = dict(challenge_module="Challenge", solution_module="Solution",
                      theorem_names=[TARGET], permitted_axioms=AXIOMS)
        (dest / "comparator.json").write_text(json.dumps(config) + "\n")
        # Builtins, theorem, axioms and primitives from Lake 4.35's comparator.
        exports = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", TARGET, *AXIOMS]
        exports.extend(("Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod "
                        "Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight "
                        "String.ofList Char.ofNat List eagerReduce Nat String String.mk "
                        "Char optParam autoParam semiOutParam outParam").split())
    else:
        require(digest(solution) == JOURNAL_SHA, "journal bridge digest mismatch")
        exports = AXIOMS + names
        (dest / "Solution.pp").touch()
        config = dict(export_file_path="Solution.ndjson", num_threads=10,
                      pp_output_path="Solution.pp", pp_declars=names,
                      stack_size_bytes=536870912, permitted_axioms=AXIOMS,
                      unpermitted_axiom_hard_error=True, nat_extension=True,
                      string_extension=True, print_success_message=True)
        (dest / "nanoda.json").write_text(json.dumps(config) + "\n")
    (dest / "targets").write_text(" ".join(exports) + "\n")
    (dest / "Challenge.lean").write_bytes(source)
    (dest / "Solution.lean").write_bytes(solution)
    audit = "import Solution\n" + "".join(f"#print axioms {name}\n" for name in names)
    (dest / "Audit.lean").write_text(audit)
    print(f"{mode}  Challenge.lean  {len(source)} bytes  {digest(source)}")
    print(f"{mode}  Solution.lean   {len(solution)} bytes  {digest(solution)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["journal", "standalone"])
    parser.add_argument("input", type=Path, help="authorized local Challenge.lean")
    parser.add_argument("output", type=Path, help="new private directory outside the repository")
    args = parser.parse_args()
    prepare(args.mode, args.input, args.output.resolve())
