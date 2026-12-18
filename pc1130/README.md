# PC-1130 and the sharp mass threshold

**Zih-Heng Liang** (Peking University) and **Yiheng Fan** (Peking University)

[Problem page](https://openrsi.foundation/openrsi-physics/#commons/p/PC-1130) · [Authorized access](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks) · [Journal bridge report](journal.txt) · [Single-file report](standalone.txt)

The proof establishes the nonnegativity requested by the PC-1130 Lean milestone throughout the **closed** trimer window, with no reflection-parity assumption. The public problem page describes the milestone in terms of lower boundedness at unitarity. The supplied Lean target uses a charge inequality. The equivalence below explains the connection. The two local builds address different questions. Lean 4.24 connects the supplied definitions to the position-space theorem in this repository. Lean 4.35 checks a single-file proof of the requested direction using the repository's charge theorem. Neither run is a Physics Commons verdict. No submission is claimed.

## Which statements are equivalent?

Fix $m>0$ and $\mu>0$. Write $W(m)$ for the subsystem condition in PC-1130, $P(m,\mu)$ for nonnegativity on **every** admissible charge at those parameters, and $B_0(m,\mu)$ for a lower bound on the unit sphere for the Moser–Seiringer form at coupling $\gamma=0$. For $B_0$ fix any four Fourier maps satisfying [`Journal.transforms`](../formal/JournalProblem.lean). Their existence is part of [`JournalAudit.verified`](../formal/JournalAudit.lean).

| Logical relation | Meaning and proof |
|---|---|
| $W(m)\Rightarrow P(m,\mu)$ | The requested direction. The original target takes one charge at a time, universally quantified. The subsystem hypothesis already includes positive mass. |
| $W(m)\iff 1/\alpha_*\le m\le\alpha_*$ | `window_iff` uses the exact critical ratio. Both endpoints are included. |
| $P(m,\mu)\iff B_0(m,\mu)$ | `all_charges_iff_journal` transports the **whole charge test** to zero-coupling boundedness for the specified transforms. This is a fixed-parameter equivalence. |
| $P(m,\mu)\iff W(m)$ | `all_charges_iff_window` uses the released sharp classification in addition to the preceding equivalences. Its right-to-left implication gives the target. Its left-to-right implication is an additional result. |

The converse concerns the universal test. Nonnegativity for a single charge would not imply a mass condition, as the zero charge illustrates. The PC-1130 Lean implication alone gives no conclusion outside the window. It does not by itself establish the finite-coupling classification, collapse, closure or Hamiltonian results of the project. We make no claim of equivalence between the official target and that full theorem.

## How the bridge works

[Bridge.lean.in](Bridge.lean.in) is shared by both builds. The names below are in `PC1130Proof`.

1. **Mass convention.** `source_score` rewrites the test using the project's trimer function at $1/(1+m)$. `mass_test` uses the unique root and strict monotonicity to test $1/m\le\alpha_*$. Applying it also at the reciprocal mass gives `window_iff`. There is no rounded cutoff.
2. **Charges.** `domain_iff` constructs a measurable `Stability.Initial` representative for each admissible almost-everywhere strongly measurable charge, and proves the reverse implication. Equality here is almost everywhere. The exchange terms evaluate the charge at several different momentum arguments. The proof uses `site_ae` and the measure-preserving particle permutations to transport null sets.
3. **Form and normalization.** `reassociate_preserves` changes the nesting of product measures. `exchange_eq` identifies the signed exchange density with the corresponding lab expression after this change. By `form_eq` the factor multiplying `labT` is $2\pi^2 b>0$, where $b=m/(1+m)$. In the [original units](../formal/Stability/MSForm.lean), `form_eq_msT` gives equality with `msT` on the representative. `terms_integrable` proves integrability of the diagonal density and the combined real exchange density. This rules out relying on Lean's default integral value for a nonintegrable function.

[Journal.lean.inc](Journal.lean.inc) completes the Lean 4.24 comparison. `all_charges_iff_unitary` passes through [`unitary_stable_iff`](../formal/Stability/Collapse.lean). A lower bound excludes any negative charge by the collapse argument. Conversely the charge inequality supplies a lower bound through the shifted energy identity. `all_charges_iff_journal` then uses the Fourier and tensor identifications to compare the position-space energy graphs. This step does not infer equivalence just because two mass thresholds agree. Finally `all_charges_iff_window` specializes `JournalAudit.verified` at zero coupling.

[Standalone.lean.inc](Standalone.lean.inc) instead applies [`Stability.sharp_charge_iff`](../formal/Stability/SharpCharge.lean) in the direction from the mass window to nonnegativity, then transfers the estimate to the given charge. It shares the analytic argument with the journal proof. The two toolchains check related proofs of the same mathematical result.

## Access and provenance

Please cite **OpenRSI-Physics, [Physics Commons: an open problem platform for physics](https://openrsi.foundation/openrsi-physics/#commons) (2026), PC-1130**. The problem page credits [Endo and Castin (2015)](https://arxiv.org/abs/1507.05580), [Moser and Seiringer (2018)](https://research-explorer.ista.ac.at/download/154/5729) and [Castin (2025)](https://doi.org/10.5802/crphys.244). The trimer convention follows [Correggi, Dell’Antonio, Finco, Michelangeli and Teta (2012)](https://arxiv.org/abs/1201.5740). See also [Bo Chen’s partial result](https://github.com/OpenRSI-Foundation/physics-commons/issues/792) and our [literature notes](../LITERATURE.md).

Obtain your own authorized copy from the [dataset page](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks) and follow its terms. Keep the canary in local copies. Do not redistribute dataset files or use the covered material, derived solutions or trajectories for model training or fine-tuning. The repository licenses do not grant access to those inputs or override the terms. Keep the task, working directories, exports, logs and assembled proofs private and out of public CI.

The pinned revision is `dae5be249ad02623ba54ac2201d97532e498ae38`. The [task listing](https://huggingface.co/api/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/dae5be249ad02623ba54ac2201d97532e498ae38/tasks/PC-001130/environment/task/files/lean) and [verifier listing](https://huggingface.co/api/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/dae5be249ad02623ba54ac2201d97532e498ae38/tasks/PC-001130/tests/verifier/lean) identify the same 2,507-byte `Challenge.lean`, Git blob `69b7735740d72de14c0aac9cdc620a3cf86b0763`. Only that authorized file is needed for the comparisons below. No dataset download is automated.

[prepare.py](prepare.py) checks its SHA-256 **before** using any byte offsets. It inserts our lemmas between the supplied definitions and target, names the local exchange integrand for use in the proofs, and replaces only the placeholder proof at the end of the target. The journal build adds an import. The standalone build flattens the 206-module closure of `Stability.MSSharp` after applying the two existing compatibility patches to a private copy of the project's sources. It scopes the modules in sections and removes their imports and local `Elab.async false` directives. Both builds check the unchanged definition block, target signature and entire generated solution digest. The public templates intentionally need the local input before elaboration.

## Reproduce the local checks

Use Linux x86-64, Bash, Python 3.10+, GNU patch, Git and the [repository build prerequisites](../VERIFICATION.md). Start in the repository root. Set `PC_INPUT` to the absolute path of your authorized `Challenge.lean`. Use a private directory outside every public checkout. The commands below assume a fresh shell and a temporary directory outside the repository.

```bash
set -euo pipefail
umask 077
unset LEAN_PATH
export LEAN_ABORT_ON_PANIC=1 LEAN_NUM_THREADS=8
ulimit -s 524288
root=$PWD
work=$(mktemp -d)
git hash-object "$PC_INPUT"
python3 pc1130/prepare.py journal "$PC_INPUT" "$work/journal"
python3 pc1130/prepare.py standalone "$PC_INPUT" "$work/standalone"
```

### Lean 4.24.0 and the journal theorem

Run `make verify JOBS=4` once in a fresh checkout to obtain the verified project and tools. Its minimal Mathlib build needs to be extended to include the umbrella `Mathlib` import required by the input. The commands use the tool locations created by the default `make verify`. With an existing matching full build, set `project` to its absolute path and skip the build line.

```bash
(
  v="$root/.checks/lean424"
  export PATH="$v/lean-4.24.0-linux/bin:$v/lean4checker/.lake/build/bin:$v/lean4export/.lake/build/bin:$v/lean-4.37.0-linux/bin:$PATH"
  project="$v/project"
  (cd "$project" && lake build Mathlib)
  lp=$(cd "$project" && lake env printenv LEAN_PATH)
  cd "$work/journal"
  export LEAN_PATH="$PWD:$lp"
  lean --version
  for mod in Challenge JournalProblem JournalAudit Solution; do
    lean -o "$mod.olean" "$mod.lean"
  done
  lean --run "$root/pc1130/Compare.lean"
  lean Audit.lean
  lean4checker --verbose Solution
  lean4export Solution -- $(cat targets) > Solution.ndjson
  sha256sum Solution.ndjson
  nanoda_bin nanoda.json
)
```

[Compare.lean](Compare.lean) loads the two compiled modules separately. It checks the input namespace and target for matching universe parameters, origin in the expected module, and expression equality up to binder names and annotations (`Lean.Expr.eqv`). For definitions and generated helper theorems it also checks the bodies. The target proof is deliberately different. `lean4checker` replays the new module against its imports. Nanoda checks the exported roots and dependencies with an explicit three-axiom allowlist. The pretty-printed declarations in `Solution.pp` must stay private. See [journal.txt](journal.txt) for the versions and counts.

### Lean 4.35.0 and the single-file proof

Use the [Lean 4.35.0 Linux distribution](https://github.com/leanprover/lean4/releases/tag/v4.35.0) with its bundled `leanexport` and `lake comparator`. Set `LEAN435` to the absolute path of the extracted toolchain directory. Build the pinned [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) or use its matching cache. The single-file elaboration and kernel replay can take a long time.

```bash
(
  export PATH="$LEAN435/bin:$PATH"
  lean --version
  git clone --depth 1 --branch v4.35.0 https://github.com/leanprover-community/mathlib4.git "$work/mathlib"
  cd "$work/mathlib"
  test "$(git rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
  lake exe cache get
  lp=$(lake env printenv LEAN_PATH)
  cd "$work/standalone"
  export LEAN_PATH="$PWD:$lp"
  for mod in Challenge Solution; do
    lean -j8 -o "$mod.olean" "$mod.lean"
    leanexport "$mod" -- $(cat targets) > "$mod.ndjson"
  done
  lean Audit.lean
  sha256sum Challenge.ndjson Solution.ndjson
  compare_pc1130_export() {
    lake comparator --config=comparator.json --challenge-from-export=Challenge.ndjson \
      --solution-from-export="$1"
  }
  if compare_pc1130_export Challenge.ndjson >negative.log 2>&1; then exit 1; fi
  grep -F "Illegal axiom detected: 'sorryAx'" negative.log
  compare_pc1130_export Solution.ndjson
)
```

The input alone is expected to warn about its placeholder. The negative control intentionally feeds that unresolved export to the solution side. The positive check uses the separately elaborated proof. See [standalone.txt](standalone.txt) for the actual results. These commands exercise local Lean tools. They do not run the platform wrapper or test its resource limits. No access to a submission service is required.
