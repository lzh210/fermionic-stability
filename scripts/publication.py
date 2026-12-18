# SPDX-License-Identifier: Apache-2.0
"""Assemble the article, arXiv sources and citation metadata. No uploading.

Run from the repository with Python 3.10+, pdfLaTeX, pdfinfo and pdffonts.
Only explicit inputs are copied. Work files and external PDFs are excluded.
The TeX engine runs without shell escape in a fresh temporary directory.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from clean_verify import CLOSURE_FILE, INPUTS, ROOT, collect, require
from model_verify import EXTRA_INPUTS, SOURCE

PAPER = ROOT / "paper"
# SoftwareVersion in the manuscript cites the original Lean sources.
REPOSITORY_VERSION = "1.1.1"
RELEASE_DATE = "2026-12-18"
AUXILIARY = (
    "PhysicalAudit.lean", "PhysicalClosureAudit.lean", "PositionAudit.lean", "TensorAudit.lean",
    "ModelDependencies.lean", "ExportRoots.lean", "DependencyAudit.lean", "Replay.lean",
    "ArticleAudit.lean", "JournalProblem.lean", "JournalAudit.lean",
    "lakefile.toml", "lake-manifest.json", "lean-toolchain",
)
SUPPORT = (
    "LICENSE", "NOTICE", "VERIFY-MODEL.md", "MODEL_AUDIT.md", "paper/LICENSE",
    "cert/cartesian.py", "cert/polynomial.py", "cert/rectangle.py", "cert/rectangles.json",
    "numerics/cartesian.py", "results/cartesian.json", "results/rectangle.txt",
    "results/lean-statement-model.txt", "results/lean-model-dependencies.txt",
    "results/lean-model-clean-check.txt", "results/lean-model-sources.txt",
    "scripts/model_verify.py", "scripts/clean_verify.py", "scripts/export_audit.py",
    "scripts/compare_exports.py", "scripts/lean_quartic.py", "scripts/lean_rectangles.py",
    "scripts/lean437_verify.py", "scripts/lean437.patch", "scripts/lean437-model.patch",
    "scripts/lean437/lean-toolchain", "scripts/lean437/lakefile.toml",
    "scripts/lean437/lake-manifest.json", "scripts/lean437/ExportRoots.lean",
    "scripts/lean437_controls.py", "scripts/article_verify.py", "scripts/journal_verify.py",
    "scripts/prepare_sources.py",
    "scripts/lean4lean_verify.py", "scripts/lean4lean-424.patch", "scripts/lean4lean-437.patch",
)
RECORDS = (
    "lean-actions",
    "lean-model-build", "lean-model-comparison", "lean-model-complement",
    "lean-article-check", "lean-article-statement", "lean-article-rendering", "lean424-inputs",
    "lean437-inputs", "lean437-model-con-leche", "lean437-model-con-ron",
    "lean437-model-report", "lean437-model-statement", "lean437-model-sources",
    "lean437-article", "lean437-article-statement", "lean437-controls",
    "lean-model-report", "lean-model-repeat", "lean-model-replay", "lean-model-replay-names",
    "lean-article", "lean-journal", "lean437-journal", "lean437-model-paranoid",
    "lean4lean-424", "lean4lean-437",
    "lean-journal-check", "lean-journal-rendering",
)
INTRO = """# Supporting sources for the mass-threshold article

{byline}

Keep the extracted file structure. Run these commands in the directory
containing this README, next to the folders formal, scripts and cert.

    sha256sum --check SHA256SUMS
    python3 -S cert/cartesian.py
    python3 -S cert/rectangle.py
    python3 -S scripts/lean_quartic.py --compare
    python3 -S scripts/lean_rectangles.py --compare

The first scalar check reads the polynomial coefficients in the article
source ../main.tex. No TeX engine is needed for the proof. To repeat the
optional floating point diagnostics, use Python with numpy 2.2.6 and
scipy 1.15.3 and run `python3 numerics/cartesian.py --check`.

See [the model audit](MODEL_AUDIT.md) and [verification guide](VERIFY-MODEL.md).
With a new working directory and the Linux tools in the guide, run

    python3 scripts/model_verify.py --work "$PWD/verification" --jobs 4

This rebuilds the proof from source and checks the full statement
Stability.audited_source_model, including closure and the Fourier and
tensor comparisons. To check the downstream position-space formulation
ArticleAudit.article as well, run

    python3 scripts/article_verify.py --work "$PWD/article-check" --verification "$PWD/verification"

For an independent reading of the source equations, start with
formal/JournalProblem.lean, which imports only Mathlib. To check the
equality of the energy graphs and the theorem JournalAudit.verified
using the completed build, run

    python3 scripts/journal_verify.py --work "$PWD/journal-check" --verification "$PWD/verification"

The hosted rebuild report is in results/lean-actions.txt.
The full local logs are in results/lean-model-report.txt,
results/lean-model-repeat.txt, results/lean-article.txt and
results/lean-journal.txt. The two local downstream runs also used
--fresh. The repository and ancillary files share these reports.

The separate Lean 4.37 comparison and negative controls are optional.
The last command also tests changing the disjoint exchange sign.

    python3 scripts/lean437_verify.py --work "$PWD/check437" --jobs 4
    python3 scripts/lean437_controls.py --verification "$PWD/check437" --work "$PWD/controls437"
    python3 scripts/article_verify.py --version 437 --verification "$PWD/check437" --work "$PWD/article437"
    python3 scripts/journal_verify.py --version 437 --verification "$PWD/check437" --work "$PWD/journal437" --control

Code and certificate data use the Apache License 2.0. The paper uses
CC BY 4.0. See NOTICE, LICENSE and paper/LICENSE.
"""


def data(path):
    file = ROOT / path
    require(file.is_file() and not file.is_symlink(), f"expected a regular file at {path}")
    return file.read_bytes()


def checksum(payload):
    return sha256(payload).hexdigest()


def sums(files):
    return "".join(f"{checksum(v)}  {n}\n" for n, v in sorted(files.items())).encode("ascii")


def archive(files):
    """Stable order, permissions and timestamps. No directory entries or symlinks."""
    output = BytesIO()
    with ZipFile(output, "w", ZIP_DEFLATED, compresslevel=9) as z:
        for name, content in sorted(files.items()):
            require(re.fullmatch(r"[a-zA-Z0-9._/-]+", name) and
                    all(p not in {"", ".", ".."} for p in name.split("/")), f"bad name {name}")
            entry = ZipInfo(name, (2026, 12, 17, 0, 0, 0))
            entry.external_attr = 0o100644 << 16
            entry.create_system = 3
            z.writestr(entry, content, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(output) as z:
        require(z.namelist() == sorted(files) and z.testzip() is None, "bad archive")
        for name, content in files.items():
            require(z.read(name) == content, f"bad entry {name}")
    return output.getvalue()


def matching_zip(path, files):
    with ZipFile(path) as z:
        require(z.namelist() == sorted(files), f"file list mismatch in {path}")
        for name, content in files.items():
            require(z.read(name) == content, f"content mismatch in {name}")


def proof():
    root = ROOT / "formal"
    modules = collect(SOURCE.module, root)
    require(len(modules) == 299, "expected the frozen 299-module proof")
    items = {"formal/" + f: data("formal/" + f) for f in [*modules, *AUXILIARY]}
    for f, h in {**INPUTS, **CLOSURE_FILE, **EXTRA_INPUTS}.items():
        require(checksum(items["formal/" + f]) == h, f"statement hash mismatch for {f}")
    items["formal/Stability.lean"] = f"import {SOURCE.module}\n".encode()
    # The research workspace may contain additional unrelated theorems.
    # Only the default target list of the replay driver is specialized.
    replay = items["formal/Replay.lean"].decode()
    a = replay.index("def goalsToCheck")
    b = replay.index("def main ", a)
    replay = replay[:a] + """def goalsToCheck : List Name :=
  [`Stability.audited_source_model, `Stability.audited_physical_result,
   `Stability.verified_threshold, `Stability.heavy_rectangle, `Stability.light_rectangle]

""" + replay[b:]
    items["formal/Replay.lean"] = replay.encode()
    items.update({n: data(n) for n in SUPPORT})
    for name in RECORDS:
        path = f"results/{name}.txt"
        items[path] = data(path)
    # The standalone proof ZIP has a different directory name. Give readers
    # of either publication package commands relative to this guide.
    guide = items["VERIFY-MODEL.md"].decode()
    guide = guide.replace("Extract the ZIP, change into `stability-source-model` and run",
                          "Run the following in the directory containing this guide.")
    guide = guide.replace(r"\(", "$").replace(r"\)", "$")
    items["VERIFY-MODEL.md"] = guide.encode()
    return items


def manuscript():
    """Expand only the known top-level include statements."""
    files = {"paper/cartesian.tex": data("paper/cartesian.tex")}

    def include(match):
        name = "paper/" + match[1] + ".tex"
        require(name not in files, f"repeated include {name}")
        files[name] = data(name)
        return files[name].decode("ascii").rstrip("\n")

    text = re.sub(r"(?m)^\\input\{([a-z_]+)\}[ \t]*$", include,
                  files["paper/cartesian.tex"].decode("ascii"))
    require(text.startswith(r"\documentclass") and text.count(r"\begin{document}") == 1 and
            text.count(r"\end{document}") == 1, "invalid article")
    require(not re.search(r"\\(?:input|include|includegraphics|bibliography)\b", text),
            "unexpanded TeX dependency")
    require(not re.search(r"\b(?:TODO|FIXME|TBD)\b|/workspace/|/home/|example\.com", text),
            "draft artifact in article")
    modules = set(collect(SOURCE.module, ROOT / "formal"))
    for names in re.findall(r"\\lean\{([^}]+)\}", text):
        for module in names.split(","):
            require("Stability/" + module.strip() + ".lean" in modules, f"unknown module {module}")
    return text, files


def metadata(source):
    fields = dict(re.findall(r"\\newcommand\{\\(\w+)\}\{([^{}]*)\}",
                             (PAPER / "metadata.tex").read_text()))
    require(re.fullmatch(r"\d+\.\d+\.\d+", fields["SoftwareVersion"]), "invalid version")
    repo = fields["RepositoryURL"]
    require(not repo or re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", repo, re.ASCII),
            "provide a GitHub repository URL or leave RepositoryURL empty")
    begin, end = r"\begin{abstract}", r"\end{abstract}"
    abstract = " ".join(source.split(begin, 1)[1].split(end, 1)[0].split())
    fields["Abstract"] = abstract.replace("~", " ")
    require(0 < len(fields["Abstract"]) <= 1920 and fields["Abstract"].isascii(),
            "invalid abstract")
    require(all(fields[n] for n in ("PaperTitle", "PaperAuthors", "PaperAffiliation", "PaperDate")),
            "incomplete author details")
    fields["Authors"] = fields["PaperAuthors"].split(" and ")
    require(all(name == name.strip() and len(name.split()) >= 2 for name in fields["Authors"]),
            "each author needs given and family names")
    return fields


def cite(fields):
    date = datetime.strptime(fields["PaperDate"], "%d %B %Y").date()
    authors = ""
    for name in fields["Authors"]:
        given, family = name.rsplit(" ", 1)
        authors += (f'  - family-names: {json.dumps(family)}\n'
                    f'    given-names: {json.dumps(given)}\n'
                    f'    affiliation: {json.dumps(fields["PaperAffiliation"])}\n')
    text = ('cff-version: 1.2.0\n'
            'message: "Please cite the accompanying article when using this proof."\n'
            'type: software\n'
            f'title: {json.dumps("Lean 4 proof of " + fields["PaperTitle"].lower())}\n'
            f'authors:\n{authors}license: Apache-2.0\n')
    text += f'version: {json.dumps(REPOSITORY_VERSION)}\ndate-released: {RELEASE_DATE}\n'
    if fields["RepositoryURL"]:
        text += f'repository-code: {json.dumps(fields["RepositoryURL"])}\n'
        text += f'url: {json.dumps(fields["RepositoryURL"] + "/releases/tag/v" + REPOSITORY_VERSION)}\n'
    text += ('preferred-citation:\n'
             '  type: unpublished\n'
             '  status: preprint\n'
             f'  title: {json.dumps(fields["PaperTitle"])}\n'
             '  authors:\n' + "".join("  " + line + "\n" for line in authors.splitlines()) +
             f'  year: {date.year}\n'
             '  license: CC-BY-4.0\n')
    return text.encode()


def byline(fields, *, markdown=False):
    mark = "**" if markdown else ""
    joiner = " and " if markdown else ", "
    return joiner.join(f'{mark}{name}{mark} ({fields["PaperAffiliation"]})'
                       for name in fields["Authors"])


def arxiv_files(text, fields):
    anc = proof()
    anc["README.md"] = INTRO.format(byline=byline(fields, markdown=True)).encode("ascii")
    anc["SHA256SUMS"] = sums(anc)
    require(not any(n.lower().endswith((".tex", ".pdf", ".zip", ".olean")) for n in anc),
            "unexpected ancillary file type")
    return {"main.tex": text.encode("ascii"), **{"anc/" + n: f for n, f in anc.items()}}


def compile_paper(source, fields):
    """Use the exact flattened file that will be uploaded, with no ancillary files on disk."""
    with TemporaryDirectory(prefix="stability-paper-") as temp:
        root = Path(temp)
        (root / "main.tex").write_bytes(source)
        stamp = datetime.strptime(fields["PaperDate"], "%d %B %Y").replace(tzinfo=timezone.utc)
        env = dict(PATH=os.environ["PATH"], HOME=temp, TZ="UTC", LANG="C.UTF-8",
                   SOURCE_DATE_EPOCH=str(int(stamp.timestamp())), FORCE_SOURCE_DATE="1")
        print(subprocess.check_output(["pdflatex", "--version"], text=True,
                                      cwd=root, env=env).splitlines()[0])
        previous = None
        for run in range(1, 6):
            res = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                                  "-file-line-error", "-interaction=nonstopmode", "main.tex"],
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=root, env=env)
            require(res.returncode == 0, res.stdout[-1600:].decode(errors="replace"))
            current = ((root / "main.aux").read_bytes(), (root / "main.out").read_bytes())
            if previous == current:
                break
            previous = current
        else:
            raise RuntimeError("cross-references did not stabilize")
        log = (root / "main.log").read_text(errors="replace")
        errors = [s for s in log.splitlines() if re.search(
            r"Overfull|Underfull|[Ww]arning:|Undefined|undefined|Missing character|Rerun to get", s)]
        require(not errors, "\n".join(errors[:16]))
        pdfinfo = subprocess.check_output(["pdfinfo", "main.pdf"], text=True, cwd=root, env=env)
        details = dict(re.findall(r"(?m)^([\w ]+):[ \t]+(.+)$", pdfinfo))
        require(details.get("Author") == fields["PaperAuthors"] and
                details.get("Title") == fields["PaperTitle"], "PDF metadata mismatch")
        require(details.get("JavaScript") == "no" and details.get("Encrypted") == "no",
                "unexpected PDF features")
        fonts = subprocess.check_output(["pdffonts", "main.pdf"], text=True, cwd=root, env=env)
        rows = fonts.splitlines()[2:]
        require(rows and all("Type 3" not in row and row.split()[-5] == "yes" for row in rows),
                f"check font embedding\n{fonts}")
        pages = int(details["Pages"])
        print(f"Article stabilized after {run} passes, {pages} pages, "
              f"{len(rows)} embedded fonts, no TeX warnings.")
        return (root / "main.pdf").read_bytes(), pages


def submission(fields, pages):
    comments = f"{pages} pages, 0 figures. Lean 4 proofs and verification scripts in ancillary files."
    if fields["RepositoryURL"]:
        comments += " Paper and code at " + fields["RepositoryURL"] + "/releases/tag/v" + REPOSITORY_VERSION
    rows = [
        ("Title", fields["PaperTitle"]),
        ("Authors", byline(fields)),
        ("Abstract", fields["Abstract"]),
        ("Comments", comments),
        ("Suggested primary category", "math-ph"),
        ("Optional cross-list", "cond-mat.quant-gas"),
        ("Paper license", "CC BY 4.0"),
        ("Top-level source and compiler", "main.tex with pdfLaTeX (TeX Live 2025)"),
    ]
    return ("\n\n".join(key + "\n" + value for key, value in rows) + "\n").encode("ascii")


def write(path, content, check):
    if check:
        require(path.is_file() and path.read_bytes() == content, f"outdated {path}")
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)


def emit_zip(path, files, check):
    if not check:
        write(path, archive(files), False)
    matching_zip(path, files)
    digest = checksum(path.read_bytes())
    write(path.with_name(path.name + ".sha256"), f"{digest}  {path.name}\n".encode(), check)
    print(f"Checked {len(files)} files in {path.name}, SHA-256 {digest}")


def publish(out, *, check=False, pdf=True):
    tex, _ = manuscript()
    fields = metadata(tex)
    files = arxiv_files(tex, fields)
    if pdf:
        compiled, pages = compile_paper(files["main.tex"], fields)
        write(out / "pdf/cartesian.pdf", compiled, check)
        write(out / "arxiv-metadata.txt", submission(fields, pages), check)
    emit_zip(out / "stability-arxiv.zip", files, check)
    write(ROOT / "CITATION.cff", cite(fields), check)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, default=ROOT / "output")
    ap.add_argument("--check", action="store_true", help="compare to an existing local build")
    ap.add_argument("--no-pdf", action="store_true", help="build only TeX sources and citation")
    args = ap.parse_args()
    publish(args.output, check=args.check, pdf=not args.no_pdf)
