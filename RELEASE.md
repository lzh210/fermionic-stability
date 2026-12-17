# Building the release

The repository is self-contained for the article and proof sources. The verification tools fetch the upstream compilers and source dependencies. No command below publishes anything.

## Metadata

[paper/metadata.tex](paper/metadata.tex) is the common source for the title, author name, affiliation, date and public repository URL. Rebuild the release if the URL changes. The paper, submission comments and citation file use [the same repository address](https://github.com/lzh210/fermionic-stability). Retain the AI assistance disclosure in the article.

## Build and check

Use Python 3.10 or later, GNU Make, pdfLaTeX with the packages in [preamble.tex](paper/preamble.tex), and Poppler's `pdfinfo` and `pdffonts`. The reference build used TeX Live 2025. Start in the repository root.

```sh
make release
make check-release
make quick
(cd output && sha256sum --check SHA256SUMS)
```

The build expands the article into a single ASCII file and compiles it in an empty directory with shell escape disabled. It requires stable cross-references, a clean final TeX log, embedded fonts, and agreement of the title and author with the metadata. It regenerates [CITATION.cff](CITATION.cff) and the repository checksum list. The proof inputs are checked against the source manifest of the clean build. A new proof version needs fresh verification and a corresponding new manifest.

| Local output | Purpose |
|---|---|
| `output/pdf/cartesian.pdf` | Article for reading and checking the submission preview |
| `output/stability-github.zip` | Standalone repository tree under `fermionic-stability/` |
| `output/stability-arxiv.zip` | Source upload with `main.tex` and `anc/` at the top level |
| `output/arxiv-metadata.txt` | Plain text fields to use in the submission interface |
| `output/SHA256SUMS` | Checksums relative to `output/` |

The repository archive contains no Git history, compiled Lean objects, dependency checkouts, nested archives or local configuration. Preserve the hidden files when importing it into a new repository. `.github/workflows/verify.yml` runs the exact and numerical checks on pushes and pull requests. A manual workflow run can opt into the full source rebuild and kernel checks. For local verification use [VERIFICATION.md](VERIFICATION.md).

The ZIP files use a fixed entry order, timestamps and permissions. Repeated builds in the same reference toolchain should be identical. Other releases of TeX, fonts, Poppler or zlib can affect output bytes. The checks compare archive members individually. The published digests refer to particular files and do not authenticate the identity of a publisher.

## Submitting the article

Use the source archive with [arXiv's TeX workflow](https://info.arxiv.org/help/submit_tex.html). Select `main.tex` and pdfLaTeX. [TeX Live 2025](https://info.arxiv.org/help/faq/texlive.html) was used locally. The bibliography is included inline. The flattened source compiles independently of the [ancillary files](https://info.arxiv.org/help/ancillary_files.html). Keep the directory structure intact so that readers can run the checks in `anc/`. The URL identifies the repository, while the submission contains the proof for this version of the paper.

Review the [metadata](https://info.arxiv.org/help/prep.html), category and any cross-list against the [category descriptions](https://arxiv.org/category_taxonomy). The suggestions are `math-ph` and, if appropriate, `cond-mat.quant-gas`. Use [CC BY 4.0](https://info.arxiv.org/help/license/index.html) for the article. The code has its own Apache-2.0 license. Check the server-generated preview, ancillary listing, attribution and [moderation guidance](https://info.arxiv.org/help/moderation/index.html) before author approval. A local build cannot establish arXiv acceptance or substitute for the author's review.
