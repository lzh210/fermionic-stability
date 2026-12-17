# The stability threshold in the physical variables

This source distribution contains the 299 Lean modules imported by the result below, a one-line project import and verification tools. It excludes the rest of the research tree. Its contents are sufficient to check the estimates, the definition of stability, the identification of the form, and its semibounded closure.

```lean
Stability.audited_source_model :
    (((Contact.WellDefined ∧ Contact.Threshold) ∧ Contact.ClosureAtThreshold) ∧
      Contact.FourierEquivalence) ∧ Contact.TensorEquivalence
```

The ratio of the larger mass to the smaller mass may be as large as the critical trimer ratio, including equality. Equivalently, when the two masses are $1/2$ and $m/2$, the exact condition is $1/\alpha_* \le m \le \alpha_*$. Here $13.6069656978993 < \alpha_* < 13.6069656978995$. The coupling is any finite real form parameter.

## Start with the statement

There are five statement files, all in the `Contact` namespace. They import no proof module.

1. [PhysicalModel](formal/Stability/PhysicalModel.lean) defines the two energy graphs in the units of the papers, boundedness on the unit sphere, the critical point equation and collapse. Compare the four-body formulas with [Moser and Seiringer (2018), equations (2.1)–(2.9)](https://research-explorer.ista.ac.at/download/154/5729#page=3). Their form coupling $\alpha$ is `γ`. Compare the relative trimer with [Correggi et al. (2012), equations (2.7)–(2.16)](https://arxiv.org/pdf/1201.5740#page=6) at $N=2$.
2. [PhysicalAudit](formal/Stability/PhysicalAudit.lean) specifies the validity checks on both energy graphs. They include absolute integrability, reality of each exchange integral, uniqueness of the decomposition, density in the antisymmetric sector and the dependence on the auxiliary shift.
3. [PhysicalClosure](formal/Stability/PhysicalClosure.lean) specifies form completion using sequences and unshifted differences. It defines the associated operator graph by polarization against the entire completed domain. The operator is unique for this closure.
4. [PositionSpec](formal/Stability/PositionSpec.lean) compares the energy graphs with their position-space versions. The unitary Fourier transform is characterized on integrable square-integrable waves by the kernel $(2\pi)^{-d/2}\exp(-i x\cdot p)$. Both theorems about unitary equivalence and the existence and uniqueness of these transforms are part of the conclusion.
5. [TensorSpec](formal/Stability/TensorSpec.lean) specifies the Hilbert tensor product by the scalar product of simple tensors and density of their span. It uses Bessel potential coordinates, multiplication by the square root of the Sobolev weight after Fourier transformation. The assertions distinguish the single $H^1$ weight from products over species and products over particles. The three domains have the same lower bounds and, in the stable regime, the same closure. Equality of the initial product domains across shifts is not claimed.

The theorem uses the specified zero-range forms. The interpretation does not require a limit of finite-range potentials or a choice among other self-adjoint extensions. No checker can determine whether a formula is a faithful reading of a paper. This is why the statement is separate, and why the clean build processes it before adding the proof.

## Clean verification on Linux x86-64

Use Python 3.10 or newer, Git, GNU tar, zstd, wget, a C toolchain, standard command-line utilities and access to GitHub. The script uses only Python's standard library. Allow several hours and at least 12 GiB of scratch space. Run the following in the directory containing this guide.

```sh
sha256sum --check SHA256SUMS
python3 scripts/model_verify.py --work "$PWD/verification" --jobs 4
```

Check the checksum of the outer archive against an independent copy of the digest. A completed run exits with status zero and ends `verification/report.txt` with `Clean physical model verification succeeded`. Partial logs do not establish success.

The script starts from an empty working directory with an isolated home and search path. It verifies release digests and pinned Git commits, extracts only JavaScript assets from ProofWidgets, and builds all Lean dependencies from source except Lean's own distribution. Lean 4.24.0 is the proof compiler. The Lean 4.37.0 distribution supplies the independent Rust kernel Nanoda. This command does not use a Mathlib binary cache.

To use local upstream sources, add `--archives /path/to/archives`. Put `lean-4.24.0-linux.tar.zst`, `lean-4.37.0-linux.tar.zst` and `ProofWidgets4.tar.gz` there. [clean_verify.py](scripts/clean_verify.py) records their URLs and required SHA-256 hashes. Optionally include Git origins named `mathlib4.git`, `lean4checker.git`, `lean4export.git` and `NAME.git` for each remaining package in [lake-manifest.json](formal/lake-manifest.json). They must contain the listed commits and the relevant release tags. A new checkout is made from each origin. No build product in a working tree is copied.

## What the run checks

* On disk, the five problem files and three Lake inputs are checked against digests before and after compilation. The standalone problem export includes the definitions and their transitive dependencies. No proof file has been copied when that export is created.
* Four statement printers check the milestones and report the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. [ModelDependencies](formal/ModelDependencies.lean) traverses compiled types and proof terms. The joint theorem uses all 150 heavy and 445 light certificate cells. The Fourier and tensor comparisons use none.
* The external verifier first accepts a real cell. It must reject the same cell with the proof replaced by its type and the cell replaced by an extra axiom.
* The export of the solution must start with the entire standalone problem export, byte for byte. The verifier checks the syntax tree of the final proposition, names, axiom list and coverage of all safe project declarations. Compiler-generated `._unsafe_rec` implementations are excluded. The dependency traversal rejects any reference to such an implementation.
* Nanoda must check the exported declarations and reproduce the independent declaration count. Inspect `verification/exports/proof.pp` for its rendering of the definitions. A final `lean4checker --fresh` run uses Lean's own kernel on a wrapper around the proof and its imports, starting with an empty environment. This last step can be silent for a long time.

To compare two exported solutions from the same version, use `python3 scripts/compare_exports.py FIRST.ndjson SECOND.ndjson`. The comparison permits only numerical hygiene suffixes used exclusively as binder labels. Bound variables in the terms use de Bruijn indices. Any other change fails the comparison.

## Inspect a local build

With the pinned Lean toolchain and Lake dependencies installed, these commands run inside `formal`.

```sh
lake build
lake env lean PhysicalAudit.lean
lake env lean PhysicalClosureAudit.lean
lake env lean PositionAudit.lean
lake env lean TensorAudit.lean
lake env lean DependencyAudit.lean -o .lake/build/lib/lean/DependencyAudit.olean
lake env lean ModelDependencies.lean
ulimit -s 524288
lake env lean --run Replay.lean Stability.TensorAudit Stability.audited_source_model
```

The last command replays the project declarations over a base of library imports. It reports identical theorem statements reused by Lean and any omitted compiler implementations. Use the clean verification command for replay from an empty kernel environment and for the external checker.

