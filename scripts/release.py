# SPDX-License-Identifier: Apache-2.0
"""Build the standalone GitHub repository, arXiv submission and checksums.

Use the same program in the source workspace or in the released repository.
No external publication, Git changes or compilation of proof artifacts.
"""
from __future__ import annotations

import argparse
import posixpath
import re
from urllib.parse import urlsplit

import publication as p
from clean_verify import ROOT, require

OUT = ROOT / "output"
TEMPLATE = ROOT / "public" if (ROOT / "public/Makefile").is_file() else ROOT
DOCS = (
    "README.md", "LITERATURE.md", "VERIFICATION.md", "RELEASE.md",
    "Makefile", ".gitignore", ".gitattributes", ".github/workflows/verify.yml", "requirements.txt",
)
EXTRAS = (
    "CITATION.cff", "output/pdf/cartesian.pdf",
    "scripts/publication.py", "scripts/release.py",
    "tests/test_cartesian.py", "tests/test_rectangle.py",
    "cert/moser.py", "numerics/known.py", "results/moser.txt", "results/known.json",
)
DISTRIBUTIONS = (
    "stability-arxiv.zip", "stability-github.zip", "arxiv-metadata.txt", "pdf/cartesian.pdf",
)
# Only the reviewed proof is distributed with these recorded checks.
PINNED = {
    "results/lean-model-sources.txt": "cb679e7eca83fbd133e116f1ee12323fb67425592afa3c335d699c7fb5761198",
    "results/lean437-model-sources.txt": "200a386ae9fc38ef72bb4cda1adf76b016e13d7037780c8d65fb3e27f7af9240",
    "formal/JournalProblem.lean": "10c436d3ce080d1609299c0b07e17d32b0509967381893fa7e25af8cf891ac48",
    "formal/JournalAudit.lean": "00018b2c99203fb8b40751fb4999f5e501f44dd7d5a0a8b91973928c1e394a1d",
    "formal/ArticleAudit.lean": "93f9383bbfc8f30c9b2c666bae79ac8136565e292a619dbf9b75966653300315",
}


def verify_sources(files):
    for name, digest in PINNED.items():
        require(p.checksum(files[name]) == digest, f"review {name} and repeat verification")
    lines = files["results/lean-model-sources.txt"].decode().splitlines()
    require(len(lines) == 309, "wrong source manifest length")
    for line in lines:
        digest, name = line.split("  ")
        require(p.checksum(files["formal/" + name]) == digest, f"changed verified input {name}")
    for path, suffix in (
        ("lean-actions", r"Standalone journal verification succeeded in [0-9.]+ s\."),
        ("lean-model-report", r"Clean physical model verification succeeded in [0-9.]+ s\."),
        ("lean-model-repeat", r"Clean physical model verification succeeded in [0-9.]+ s\."),
        ("lean-model-replay", r"Kernel replay succeeded for 7183 declarations in 299 project modules\."),
        ("lean-article", r"Article comparison passed\."),
        ("lean-journal", r"Standalone journal verification succeeded in [0-9.]+ s\."),
        ("lean437-journal", r"Standalone journal verification succeeded in [0-9.]+ s\."),
        ("lean437-model-paranoid", r"Time .*, exit status 0"),
        ("lean4lean-424", r"Supplemental Lean4Lean verification succeeded in [0-9.]+ s\."),
        ("lean-model-build", r"Model export audit passed\."),
        ("lean437-model-report", r"External comparison completed in [0-9.]+ s\."),
        ("lean437-controls", r"Both external comparators rejected both controls\."),
        ("lean-journal-check", r"Checked 60001 declarations with no errors"),
        ("lean-article-check", r"Checked 61875 declarations with no errors"),
        ("lean437-article", r"Article comparison passed\."),
        ("lean4lean-437", r"Supplemental Lean4Lean verification succeeded in [0-9.]+ s\."),
    ):
        last = files[f"results/{path}.txt"].decode().strip().splitlines()[-1]
        require(re.fullmatch(suffix, last), f"incomplete record {path}")

    hosted = files["results/lean-actions.txt"]
    for source in PINNED:
        if source != "results/lean437-model-sources.txt":
            require(PINNED[source].encode() in hosted, f"hosted record does not cover {source}")
    for log, artifact in (("model-report", "proof"), ("model-repeat", "proof"),
                          ("article", "article"), ("journal", "journal-proof")):
        record = files[f"results/lean-{log}.txt"]
        digest = re.search(rb"(?m)^([0-9a-f]{64})  " + artifact.encode() + rb"\.ndjson  \(", record)
        require(digest and digest[0] in hosted, f"hosted export differs for {log}")
    for marker in (b"lean4checker --fresh succeeded on FreshRoot importing Stability.TensorAudit.",
                   b"Clean physical model verification succeeded", b"Article comparison passed.",
                   b"Checked 60001 declarations with no errors"):
        require(marker in hosted, "incomplete hosted verification")

    for short, full in (("model-build", "model-report"), ("article-check", "article"),
                        ("journal-check", "journal")):
        require(files[f"results/lean-{full}.txt"].startswith(files[f"results/lean-{short}.txt"]),
                f"report excerpt out of sync for {short}")
    for log in ("model-report", "model-repeat", "article", "journal"):
        marker = b"Fresh kernel replay succeeded" if log in ("article", "journal") else (
            b"lean4checker --fresh succeeded on FreshRoot importing Stability.TensorAudit.")
        require(marker in files[f"results/lean-{log}.txt"], f"fresh replay missing for {log}")


def check_pair(files):
    """Validate the actual ZIP entries, including every shared ancillary file."""
    with p.ZipFile(OUT / "stability-arxiv.zip") as paper:
        shared = set(p.proof())
        names = {"main.tex", "anc/SHA256SUMS", "anc/README.md"} | {"anc/" + n for n in shared}
        require(set(paper.namelist()) == names, "unexpected arXiv archive layout")
        for name in shared:
            require(paper.read("anc/" + name) == files[name], f"package mismatch in {name}")
        require(paper.read("main.tex") == p.manuscript()[0].encode("ascii"), "article mismatch")
        print(f"Both packages contain the same {len(shared)} shared supporting files.")


def review_files(files):
    """Catch packaging errors such as dead relative links and local execution paths."""
    for path, value in files.items():
        require(value, f"empty {path}")
        if path == "output/pdf/cartesian.pdf":
            require(value.startswith(b"%PDF-"), "bad PDF")
            continue
        text = value.decode("utf-8")
        require("\r" not in text and "\0" not in text, f"non-text or non-LF {path}")
        require(not re.search(r"/(?:workspace|home|Users|tmp)/[\w.-]|\.localtmp/[\w.-]|"
                              r"-----BEGIN [A-Z ]*PRIVATE KEY-----|X-Amz-Signature=[0-9a-f]", text),
                f"check for local data in {path}")
        if path.endswith(".md"):
            for dest in re.findall(r"\]\(([^)\s]+)\)", text):
                link = urlsplit(dest)
                if not link.scheme and link.path:
                    target = posixpath.normpath(posixpath.join(posixpath.dirname(path), link.path))
                    require(target in files or any(k.startswith(target + "/") for k in files),
                            f"missing target {target} in {path}")
    require(len(files) == len({n.casefold() for n in files}), "case collision")


def repository():
    files = p.proof()
    tex, paper = p.manuscript()
    files.update(paper)
    for name in DOCS:
        files[name] = p.data((TEMPLATE / name).relative_to(ROOT))
    files.update({f: p.data(f) for f in EXTRAS})
    fields = p.metadata(tex)
    require(p.byline(fields, markdown=True) in files["README.md"].decode().splitlines(),
            "README authors differ from the paper")
    require(files["NOTICE"].decode().splitlines()[1].endswith(" " + fields["PaperAuthors"]),
            "NOTICE authors differ from the paper")
    verify_sources(files)
    review_files(files)
    files["SHA256SUMS"] = p.sums(files)
    return files


def release(check):
    p.publish(OUT, check=check)
    files = repository()
    if TEMPLATE == ROOT:
        # Keep the checksum list beside the files to which it applies.
        for path, value in files.items():
            if path != "SHA256SUMS":
                require(p.data(path) == value, f"repository mismatch in {path}")
        p.write(ROOT / "SHA256SUMS", files["SHA256SUMS"], check)
    p.emit_zip(OUT / "stability-github.zip",
               {"fermionic-stability/" + n: v for n, v in files.items()}, check)
    check_pair(files)
    p.write(OUT / "SHA256SUMS", p.sums({f: (OUT / f).read_bytes() for f in DISTRIBUTIONS}), check)
    print("Release artifacts verified.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true", help="verify without writing")
    release(cli.parse_args().check)
