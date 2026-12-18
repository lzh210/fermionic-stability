# Verifying the mass threshold

## What to read

The main theorem is [`Stability.audited_source_model`](formal/Stability/TensorAudit.lean). It is a closed proposition. The five specifications, which can be built separately, occupy [PhysicalModel](formal/Stability/PhysicalModel.lean), [PhysicalAudit](formal/Stability/PhysicalAudit.lean), [PhysicalClosure](formal/Stability/PhysicalClosure.lean), [PositionSpec](formal/Stability/PositionSpec.lean) and [TensorSpec](formal/Stability/TensorSpec.lean).

For a short check of precisely the assertion in the abstract, read [ArticleAudit.lean](formal/ArticleAudit.lean). It constructs the four Fourier transforms and tests boundedness by an explicit real lower bound on the position-space unit sphere. In particular its last clause produces normalized waves of energy below every prescribed real number when the ratio exceeds the critical value. Its input is the theorem above. It imports no additional analytic argument. Compare the [printed statement](results/lean-article-statement.txt) and [Nanoda rendering](results/lean-article-rendering.txt).

A second standalone statement, [JournalProblem.lean](formal/JournalProblem.lean), takes the tensor products and the alternating double sum directly from the source equations. It imports only Mathlib. Its [proof](formal/JournalAudit.lean) establishes equality of the energy graphs and derives `Journal.Finite ∧ Journal.Sharp`. This is an independent specification of the question. The estimate itself is shared with the main theorem.

The [physical model audit](MODEL_AUDIT.md) describes the remaining human judgment in identifying the source equations. The [short verification guide](VERIFY-MODEL.md) gives the direct commands without Make.

## Manuscript revision in v1.1.1

The [revised article](output/pdf/cartesian.pdf) and the [arXiv archive](https://github.com/lzh210/fermionic-stability/releases/download/v1.1.1/stability-arxiv.zip) were built with TeX Live 2025. The split sources and the extracted `main.tex` produced identical PDFs. Only `main.tex` changed from the v1.0.1 arXiv archive. All 381 entries under `anc/` are byte-identical.

For the revision we recompiled the article and journal checks against the existing Lean 4.24.0 build and inspected 42 theorem types and their axiom dependencies, including all 27 entries in [Table 3](output/pdf/cartesian.pdf#page=29). The full source builds and kernel replays below apply to the unchanged proof sources. We did not repeat those builds for the manuscript revision.

## PC-1130 companion in v1.1.0

The [proof correspondence and reproduction guide](pc1130/README.md) and the local [4.24](pc1130/journal.txt) and [4.35](pc1130/standalone.txt) records cover a separate comparison with an authorized problem input. The hosted run below covers the underlying model proof. Public CI does not have the gated file and does not check the private assembly.

## Hosted verification for v1.0.0

Version 1.0.1 updates the byline and publication metadata. All Lean files, mathematical results and verification reports are unchanged from v1.0.0.

[Verify run 49998863745](https://github.com/lzh210/fermionic-stability/actions/runs/49998863745) ran on [commit 31a8a7f](https://github.com/lzh210/fermionic-stability/commit/31a8a7f2fab32f47db46e588b24b3c1654c0362c) with `rebuild=true`. The [arithmetic job](https://github.com/lzh210/fermionic-stability/actions/runs/49998863745/job/154120020665) passed, including the 15 regression tests. The [kernel job](https://github.com/lzh210/fermionic-stability/actions/runs/49998863745/job/154120020292) ran `make verify`, `make article` and `make journal` with four workers. The [preserved reports](results/lean-actions.txt) include the exact input digests and checker counts. The release includes the results of this run and keeps its Lean sources and verification commands unchanged.

The main target used `lean4checker --fresh`. The hosted article and journal targets used Nanoda on the downstream exports. The local checks below also replayed both downstream targets from empty environments. The hosted and local main exports are 490,673,183 bytes each with SHA-256 `3c3cc63c17ddfa5df4852872b940cc5bf92c3b2447eb1d00c40db5a33c9218d3`. The article and journal export hashes also agree between the hosted and local checks.

## Rebuild in a clean directory

Use Linux x86-64, Python 3.10 or newer, GNU Make, Git, wget, GNU tar, zstd, coreutils, a C toolchain and a system that permits a 512 MiB stack limit. Four workers are a starting point. Allow several hours, at least 12 GiB of space for the primary build and substantially more if retaining other runs. Use a filesystem with enough memory and scratch space for large kernel exports. The builds below do not require an existing Lean installation, the optional numerical packages or a TeX engine.

```sh
make quick
make verify JOBS=4
make article JOBS=4
make journal JOBS=4
```

The first target checks the repository manifest, exact scalar inequalities, all 595 quadrature cells, the two tilings, and regeneration of Lean source witnesses. It has no network dependency. The next target uses [prepare_sources.py](scripts/prepare_sources.py) to fetch pinned release archives and bare Git origins, then [model_verify.py](scripts/model_verify.py) to perform a full clean verification. The two downstream checks use [article_verify.py](scripts/article_verify.py) and [journal_verify.py](scripts/journal_verify.py) with this build. To repeat the empty-environment replay including one of these corollaries, run `make fresh-article JOBS=4` or `make fresh-journal JOBS=4`.

By default `WORK` is the absolute path to `.checks` in this repository. To repeat, use a different empty directory, for instance `make verify WORK="$PWD/.checks/run2" IN424="$PWD/.checks/inputs424"`. Pass the same `WORK` to the subsequent checks. The checks fail if their working directories already contain files. The download step is resumable. The build directories, including the checkout of every package, must start empty. `make inputs` and `make inputs437` can be run separately. Keep the two sets of inputs apart.

The first source build uses Lean 4.24.0 and its pinned Mathlib. It starts with an isolated home, checks the Lean search path, disables Mathlib's compiled cache, extracts just the required JavaScript from ProofWidgets and compiles all project and dependency modules outside the Lean distribution from source. The machine running the check still supplies the operating system and basic tools. The recorded builds used local Git origins at the pinned commits. [Pinned inputs](results/lean424-inputs.txt) also list the optional Lean4Lean source.

## What constitutes success

Require exit status zero. A complete primary run ends `.checks/lean424/report.txt` with `Clean physical model verification succeeded` and a time. For the article check, look for `Article comparison passed.` in `.checks/article424/report.txt`. For the separate transcription require `Standalone journal verification succeeded` at the end of `.checks/journal424/report.txt`. Individual phases may be silent for a long time.

| Check | What it measures | Reference |
|---|---|---|
| Source identity | 309 files including build inputs, proof closure and audit utilities | [Manifest](results/lean-model-sources.txt) |
| Standalone specification | The export of the problem, 171,809,908 bytes in the reference run, is an exact prefix of the solution export. | [Nanoda report](results/lean-model-clean-check.txt) |
| Complete project census | 7,184 safe constants in 299 modules, including 5,824 theorems | [Dependency traversal](results/lean-model-dependencies.txt) |
| Transitive proof dependencies | 5,493 local constants in 289 modules, including all 150 heavy and 445 light cells | [Traversal code](formal/ModelDependencies.lean) |
| External type checking | Nanoda checked 61,871 declarations, including library dependencies of the exported constants. | [Rendering of the model](results/lean-statement-model.txt) |
| Clean build | Lean 4.24.0 checks the standalone problem and the solution in a clean project. | [Complete run](results/lean-model-report.txt) and [repeat](results/lean-model-repeat.txt) |
| Position-space result | The extended export starts with the complete preceding export. Nanoda checks 61,875 declarations. | [Article run](results/lean-article.txt) |
| Published equations | The export from one proof root includes both graph identities, the main theorem and all 595 cells. | [Journal run](results/lean-journal.txt) and [Nanoda rendering](results/lean-journal-rendering.txt) |

Both full local builds passed `lean4checker --fresh` from an empty environment and produced the same 490,673,183-byte solution export. The [first](results/lean-model-report.txt) and [second](results/lean-model-repeat.txt) reports give its SHA-256. The separate local article and journal runs also include fresh replay of their full imports. The shorter [model](results/lean-model-build.txt), [article](results/lean-article-check.txt) and [journal](results/lean-journal-check.txt) files are excerpts ending at the external checker. A log alone is no proof. The actual terms are rebuilt from source. The exact reachable axiom set is `propext`, `Classical.choice` and `Quot.sound`. The dependency traversal discards 18 compiler implementations ending in `._unsafe_rec` from its project census and rejects any use of them in the proof. It inspects both types and values. The [export audit](scripts/export_audit.py) also checks the conclusion's expression tree, declared axioms, project coverage and certificate names.

The primary checker uses Nanoda from the Lean 4.37.0 distribution on the 4.24.0 export. This is an independent implementation of type checking. As controls, it accepts a genuine cell and rejects two altered versions. A malformed proof triggers its type checker's assertion and exits 101. The version presenting the cell as an additional axiom exits 1. `lean4checker --fresh` uses the original kernel and a different route from the compiled modules. A [separate project replay](formal/Replay.lean) uses only library imports as its base and reports identical theorem statements reused across modules. The [replay record](results/lean-model-replay.txt) counts 7,183 new declarations. Of the 7,184 distinct safe project names, [one theorem](results/lean-model-replay-names.txt) already occurs in the library base with identical type and universe parameters. The other 23 reuses come from names repeated within project modules. The [per-module replay list](results/lean-model-complement.txt) records a separate check of the 24 closure, Fourier and tensor modules with `lean4checker --verbose` over their imports.

To compare two solution exports for the same version, use `python3 scripts/compare_exports.py FIRST.ndjson SECOND.ndjson`. The [comparison of a pilot export with the clean build](results/lean-model-comparison.txt) found differences confined to numerical hygiene suffixes on three binder names. The comparison checks every use of each changed name. Bound variables use de Bruijn indices. This comparison is separate from the byte-for-byte check of the problem prefix **within each run**.

## Independent rebuild with Lean 4.37.0

Allow at least another 16 GiB of free space. Run in order.

```sh
make verify437 JOBS=4
make controls437 JOBS=4
make article437 JOBS=4
make journal437 JOBS=4
```

The [version-specific inputs](results/lean437-inputs.txt) and [post-patch source manifest](results/lean437-model-sources.txt) fix this build. [Two](scripts/lean437.patch) [patches](scripts/lean437-model.patch) adapt proof scripts to the newer Lean and Mathlib. **All five problem sources are byte-identical** across the builds. The library versions differ, so their kernel exports are checked within each version.

[The rebuild](scripts/lean437_verify.py) first compiles an obligation with only the standalone statement and the target as an axiom. This is a challenge for the comparators, never an import of the proof. The solution must justify that obligation. Both [Con-Ron](results/lean437-model-con-ron.txt) and [Con-Leche](results/lean437-model-con-leche.txt) run in verified comparison mode. Con-Ron is a Rust port of Con-Leche. These are related implementations. The [full report](results/lean437-model-report.txt) counts 66,504 declarations including 7,333 safe project constants. The comparators report 64,178 records because a mutual inductive block occupies one record. [Lean's default kernel](results/lean437-model-paranoid.txt) separately accepted the exported solution via `leanchecker-paranoid --from-export`. [The article check](results/lean437-article.txt) repeats the comparison with a downstream statement built separately with the proof off its search path.

[Negative controls](scripts/lean437_controls.py) change one inequality in a separate copy of the statement from $m\leq\alpha_*$ to $m<\alpha_*$, or replace the proof of the actual conclusion with its own type. The [control report](results/lean437-controls.txt) requires rejection of each modification by both comparators. Neither test changes the solution under review.

For the [second transcription](formal/JournalProblem.lean), the build compiles `JournalProblem.lean` on a library-only path. The solution sees this object and the main proof. A separate problem declares exactly the claim `Journal.Finite ∧ Journal.Sharp` as an obligation. [Both comparators accepted the proof](results/lean437-journal.txt) for this obligation and rejected a second problem with the leading minus removed from the disjoint exchange in [MS (2.9)](https://research-explorer.ista.ac.at/download/154/5729#page=4). This tests sensitivity to the sign. It does not establish what sign is in the paper.

## Supplemental kernel checks

After the corresponding source builds, `make lean4lean` and `make lean4lean437` use [Lean4Lean](https://github.com/digama0/lean4lean). The [driver](scripts/lean4lean_verify.py) checks the project manifest and checker revisions, builds the checker from source, and requests the transitive dependencies of the target in an initially empty replay environment. It requires all five predicates, the 595 distinct cell theorems, the three standard axioms and presence of the final theorem in the replayed environment.

These checks use **adapted** checker builds. They are supplemental evidence. They are not used by the primary or cross-version verifier.

- [4.24 patch](scripts/lean4lean-424.patch) adjusts the compiler and Batteries pins, an environment API, module loading and explicit selection and verification of the target. The driver also takes `Level.lean` from [the upstream universe-comparison fix](https://github.com/digama0/lean4lean/commit/bc9a736be9c318209992e91ef6a218864b817dcf). See [run details](results/lean4lean-424.txt).
- [4.37 patch](scripts/lean4lean-437.patch) adapts the earlier source to the new environment map and primitive lemma name. It enables quotient checking and verifies the selected target. See [run details](results/lean4lean-437.txt).

See Lean's [validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) and [external kernels](https://lean-lang.org/doc/reference/latest/External-Kernels/) for the purposes and limitations of these checks. The trust assumptions include the foundations, checker implementations, compilers, the mapping from the intended problem to the explicit definitions, and the execution environment. No automated check constitutes independent scientific peer review.
