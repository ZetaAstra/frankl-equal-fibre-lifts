# Equal-fibre lifts of union-closed families with prescribed traces

Project Zeta · candidate for independent review · 6 December 2026

The [English paper](paper.pdf) gives an explicit finite construction. Fix any union-closed skeleton, any set of marked labels, a union-closed template of nonempty support, and any positive error. Every skeleton row has the same positive number of lifts. The projection respects union, preserves the entire marked trace distribution, and preserves exactly the rows contained in the marked labels. Each external point has frequency at most the template's peak plus the error. Taking infima gives the prescribed-configuration and prescribed-trace formulas.

The universal frequency constant itself remains unknown. Frankl's conjecture remains open. The manuscript is AI-assisted and has not been formally reviewed by human peers. [Contributions](CONTRIBUTIONS.md) · [Prior work](LITERATURE.md) · [Independent mathematical review](REVIEW.md) · [中文说明](RESULTS.zh.md).

## Independent verification

Use Python 3.10 or newer, Lean 4.12.0 and a Mathlib checkout at commit `809c3fb3b5c8f5d7dace56e200b426187516535a`. Install dependencies as appropriate for the reviewer's own machine. In a shell with that Lean toolchain on PATH, the following commands prepare the pinned Mathlib build and check this package. Run them in the directory containing this README.

```sh
git clone https://github.com/leanprover-community/mathlib4.git ../mathlib-zeta
git -C ../mathlib-zeta checkout 809c3fb3b5c8f5d7dace56e200b426187516535a
(cd ../mathlib-zeta && lake exe cache get)
python3 -IB checks/verify.py --mathlib ../mathlib-zeta
```

The verifier compiles source in a fresh directory and records its output under `verification/`. The [theorem map](VERIFICATION.md) relates the paper to the final declarations. The checked-in GitHub Actions workflow is provided for a future repository. The [TeX source](paper.tex) includes [the fixed-trace corollary](trace-result.tex). Run pdfLaTeX twice in this directory to rebuild the paper.

```sh
export SOURCE_DATE_EPOCH=1796515200
export FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -interaction=nonstopmode -no-shell-escape paper.tex
pdflatex -halt-on-error -interaction=nonstopmode -no-shell-escape paper.tex
```

The release manifest uses SHA-256. On systems with GNU coreutils, run `sha256sum --check SHA256SUMS.txt` before rebuilding files. See [licences](LICENSE).
