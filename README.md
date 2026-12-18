# The sharp mass threshold for two pairs of fermions with point interactions

**Zih-Heng Liang** (Peking University) and **Yiheng Fan** (Peking University)

[Release v1.1.1](https://github.com/lzh210/fermionic-stability/releases/tag/v1.1.1) · [Revised article (PDF)](output/pdf/cartesian.pdf) · [arXiv source ZIP](https://github.com/lzh210/fermionic-stability/releases/download/v1.1.1/stability-arxiv.zip) · [PC-1130 proofs and checks](pc1130/README.md) · [Lean theorem](formal/Stability/TensorAudit.lean) · [Model audit](MODEL_AUDIT.md) · [Verification](VERIFICATION.md) · [Literature](LITERATURE.md)

For the three-dimensional $2+2$ contact form of [Moser and Seiringer](https://research-explorer.ista.ac.at/download/154/5729#page=3), stability holds **if and only if the larger mass divided by the smaller one is at most the critical trimer ratio**. Equality is included. For masses $1/2$ and $m/2$ the criterion is

$$
\max(m,1/m)\leq \alpha_*,\qquad
13.6069656978993<\alpha_*<13.6069656978995 .
$$

The exact value is $\alpha_*=a_*/(1-a_*)$, where $a_*$ is the unique root in $(0,1)$ of

$$
\frac{2}{\pi a_*^2}
\left(\frac{a_*}{\sqrt{1-a_*^2}}-\arcsin a_*\right)=1 .
$$

Stability means bounded energy from below on the unit sphere for a **fixed, finite real form coupling**. The choice of coupling does not change the mass criterion. The theorem gives a lower bound throughout the stable interval, a closed form and its self-adjoint Hamiltonian there, and normalized waves with arbitrarily negative energy outside. It concerns the specified quadratic form. A finite-range limit and a classification of other extensions lie outside its scope.

## Revised manuscript in v1.1.1

The [30-page manuscript](output/pdf/cartesian.pdf) clarifies how the three regular domains give the same lower bounds and, in the stable interval, the same closure. It expands the proofs of the signed moment identity, the endpoint estimate and collapse at fixed shift. Section 11 distinguishes the sharper intermediate coefficient derived in the paper from the bound used in Lean.

The mass threshold and the Lean proofs are unchanged. The article cites [v1.0.1](https://github.com/lzh210/fermionic-stability/releases/tag/v1.0.1) for the Lean sources. This release retains the [v1.1.0 companion](pc1130/README.md) in the GitHub package. The arXiv source archive contains the revised article and the original ancillary files.

## Correspondence with Physics Commons PC-1130

The [PC-1130](https://openrsi.foundation/openrsi-physics/#commons/p/PC-1130) Lean milestone asks for **one direction**. Inside the closed subsystem window, every admissible charge must have nonnegative form value for each positive shift. Our proof covers the entire charge domain, including both endpoints.

For each $m>0$ and $\mu>0$, the [Lean bridge](pc1130/Journal.lean.inc) proves that nonnegativity on **all** admissible charges is equivalent to lower boundedness of the specified position-space form at **zero coupling**. Applying [`JournalAudit.verified`](formal/JournalAudit.lean) also proves the converse mass criterion. The official implication alone does not give the full finite-coupling theorem above.

[Proof map and local reproduction](pc1130/README.md) · [Lean 4.24 journal comparison](pc1130/journal.txt) · [Lean 4.35 single-file comparison](pc1130/standalone.txt)

These are local checks. No Physics Commons verdict is claimed. The [official inputs](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks) require separate access. The repository includes our proof templates and builds the complete comparison privately on your machine.

## Related work

[Bo Chen (`bochencs`), Physics Commons PC-1130, #792](https://github.com/OpenRSI-Foundation/physics-commons/issues/792) established nonnegativity of the charge form in all sectors up to a mass ratio of $51/5=10.2$. Chen also proved nonnegativity throughout the closed trimer window for charges odd under simultaneous reversal of the centered spectator momenta. The theorem here covers both reflection sectors throughout that window. See the [pinned proof and certificate](https://github.com/bochencs/pc1130-fermion-stability-102/tree/2aca71dfedc6675e29e6e61564689b256924e703) and our [reproduction notes](LITERATURE.md#bo-chens-partial-solution).

## Verification reports

[The full GitHub Actions rebuild](https://github.com/lzh210/fermionic-stability/actions/runs/49998863745) and both clean local builds with Lean 4.24.0 passed empty-environment kernel replay and produced the same proof export. The [hosted report](results/lean-actions.txt) records the checked commit and all three targets. The proof uses `propext`, `Classical.choice` and `Quot.sound`. The Lean 4.37.0 comparison kept the five problem files unchanged.

| Check | Evidence |
|---|---|
| Full proof and all 595 integration cells | [Clean build](results/lean-model-report.txt) · [Repeat](results/lean-model-repeat.txt) · [Dependencies](results/lean-model-dependencies.txt) |
| Article theorem and independent transcription | [Article](results/lean-article.txt) · [Source equations](results/lean-journal.txt) |
| Second toolchain and negative controls | [Lean 4.37](results/lean437-model-report.txt) · [Endpoint and invalid proof](results/lean437-controls.txt) · [Exchange sign](results/lean437-journal.txt) |

The [verification guide](VERIFICATION.md) explains how to reproduce these checks and what they establish. The reports record the original verification runs. The [manuscript checks](VERIFICATION.md#manuscript-revision-in-v111) describe the additional checks for this revision.

## Start with the statements

For the closest transcription of the published equations, read [JournalProblem.lean](formal/JournalProblem.lean). It imports only Mathlib. The proof of [`JournalAudit.verified`](formal/JournalAudit.lean) checks that the energy graphs agree, including the completed tensor products in the regular part and the signs of the exchanges. It proves integrability of all terms as well as the sharp criterion.

The position-space result is [`ArticleAudit.article`](formal/ArticleAudit.lean). It follows from a single theorem with no hypotheses, whose five propositions are defined independently of the proof.

```lean
Stability.audited_source_model :
  (((Contact.WellDefined ∧ Contact.Threshold) ∧ Contact.ClosureAtThreshold) ∧
    Contact.FourierEquivalence) ∧ Contact.TensorEquivalence
```

| Question | Lean definitions |
|---|---|
| Which waves, energies, mass ratio and trimer are compared? | [PhysicalModel.lean](formal/Stability/PhysicalModel.lean) |
| Are all integrals defined and is the form nonvacuous? | [PhysicalAudit.lean](formal/Stability/PhysicalAudit.lean) |
| Which closure and which Hamiltonian? | [PhysicalClosure.lean](formal/Stability/PhysicalClosure.lean) |
| How are position and momentum related? | [PositionSpec.lean](formal/Stability/PositionSpec.lean) |
| How are the regular Sobolev tensor products interpreted? | [TensorSpec.lean](formal/Stability/TensorSpec.lean) |

[Section 11 of the paper](output/pdf/cartesian.pdf#page=27) maps the argument to Lean declarations. The [model audit](MODEL_AUDIT.md) compares the sources equation by equation. Neither kernel replay nor an automated comparison can decide which physical model to use.

## Reproduce the result

On Linux x86-64, with Python 3.10 or newer and GNU Make, run the following from this directory. The short checks use the Python standard library and GNU `sha256sum`.

```sh
make quick
```

To rebuild the theorem from source, also install Git, wget, GNU tar, zstd and a C toolchain. Allow several hours, internet access to public GitHub repositories and at least 12 GiB of free space. Each build uses a fresh directory. Run in order.

```sh
make verify JOBS=4
make article JOBS=4
make journal JOBS=4
```

The first command rebuilds dependencies and all 299 proof modules with Lean 4.24.0, exports the standalone definitions before compiling the proof, checks the result with Nanoda, then runs `lean4checker --fresh`. The other two commands check the position-space corollary and the separate transcription with Nanoda. The [verification guide](VERIFICATION.md) includes the independent Lean 4.37.0 build, tests with deliberately incorrect inputs and optional additional replays. [VERIFY-MODEL.md](VERIFY-MODEL.md) gives direct commands for inspecting individual modules.

For additional diagnostics, install the pinned packages in a separate Python 3.10–3.12 environment.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
make check PYTHON=.venv/bin/python
```

The integer programs in [cert](cert) recompute the inequalities. The two [generators](scripts) can reproduce the Lean witnesses. Lean verifies all 595 cells and both covers in its kernel. No simulation, quadrature in floating point or Python calculation is a premise.

## Article and citation

[LaTeX sources](paper/cartesian.tex) · [Citation metadata](CITATION.cff) · [Building the release](RELEASE.md) · [Download checksums](https://github.com/lzh210/fermionic-stability/releases/download/v1.1.1/SHA256SUMS)

Please cite the article if you use this work. Code and certificate data are distributed under the [Apache License 2.0](LICENSE). The paper and research notes are licensed under [CC BY 4.0](paper/LICENSE). See [NOTICE](NOTICE) for attributions and the paper for the disclosure of AI assistance.
