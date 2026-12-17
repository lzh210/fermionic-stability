# All commands run locally. The proof rebuild fetches pinned public dependencies.
PYTHON ?= python3
JOBS ?= 4
WORK ?= $(CURDIR)/.checks
IN424 ?= $(WORK)/inputs424
IN437 ?= $(WORK)/inputs437
V424 ?= $(WORK)/lean424
V437 ?= $(WORK)/lean437
export OPENBLAS_NUM_THREADS = 1
export OMP_NUM_THREADS = 1

.PHONY: quick integrity exact test check inputs inputs437 verify article fresh-article \
        journal fresh-journal verify437 controls437 article437 journal437 \
        lean4lean lean4lean437 paper release check-release

quick: integrity exact

integrity:
	sha256sum --quiet --check SHA256SUMS

exact:
	$(PYTHON) -S cert/cartesian.py
	$(PYTHON) -S cert/rectangle.py
	$(PYTHON) -S scripts/lean_quartic.py --compare
	$(PYTHON) -S scripts/lean_rectangles.py --compare

test:
	$(PYTHON) -m pytest -q tests
	$(PYTHON) numerics/cartesian.py --check
	$(PYTHON) numerics/known.py --check
	$(PYTHON) cert/moser.py

check: quick test

inputs:
	$(PYTHON) scripts/prepare_sources.py --directory "$(IN424)" --version 424

inputs437:
	$(PYTHON) scripts/prepare_sources.py --directory "$(IN437)" --version 437

# Each verification target needs its own NEW output directory.
verify: inputs
	$(PYTHON) scripts/model_verify.py --work "$(V424)" --archives "$(IN424)" --jobs $(JOBS)
	cd "$(V424)/project" && sha256sum --quiet --check "$(CURDIR)/results/lean-model-sources.txt"

article:
	$(PYTHON) scripts/article_verify.py --verification "$(V424)" --work "$(WORK)/article424" --jobs $(JOBS)

fresh-article:
	$(PYTHON) scripts/article_verify.py --verification "$(V424)" --work "$(WORK)/fresh-article424" --jobs $(JOBS) --fresh

journal:
	$(PYTHON) scripts/journal_verify.py --verification "$(V424)" --work "$(WORK)/journal424" --jobs $(JOBS)

fresh-journal:
	$(PYTHON) scripts/journal_verify.py --verification "$(V424)" --work "$(WORK)/fresh-journal424" --jobs $(JOBS) --fresh

verify437: inputs437
	$(PYTHON) scripts/lean437_verify.py --work "$(V437)" --archives "$(IN437)" --jobs $(JOBS)
	cd "$(V437)/project" && sha256sum --quiet --check "$(CURDIR)/results/lean437-model-sources.txt"

controls437:
	$(PYTHON) scripts/lean437_controls.py --verification "$(V437)" --work "$(WORK)/controls437" --jobs $(JOBS)

article437:
	$(PYTHON) scripts/article_verify.py --version 437 --verification "$(V437)" --work "$(WORK)/article437" --jobs $(JOBS)

journal437:
	$(PYTHON) scripts/journal_verify.py --version 437 --verification "$(V437)" --work "$(WORK)/journal437" --jobs $(JOBS) --control

lean4lean:
	$(PYTHON) scripts/prepare_sources.py --directory "$(IN424)" --version 424 --lean4lean
	$(PYTHON) scripts/lean4lean_verify.py --version 424 --verification "$(V424)" --archives "$(IN424)" --work "$(WORK)/lean4lean424" --jobs $(JOBS)

lean4lean437:
	$(PYTHON) scripts/prepare_sources.py --directory "$(IN437)" --version 437 --lean4lean
	$(PYTHON) scripts/lean4lean_verify.py --version 437 --verification "$(V437)" --archives "$(IN437)" --work "$(WORK)/lean4lean437" --jobs $(JOBS)

paper:
	$(PYTHON) scripts/publication.py

release:
	$(PYTHON) scripts/release.py

check-release:
	$(PYTHON) scripts/release.py --check
