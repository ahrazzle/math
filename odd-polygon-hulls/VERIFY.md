# Verifying a result

Start in this project directory (`odd-polygon-hulls/`). [The math review](results/odd-polygon-hulls/REVIEW.md) explains which statement to compare with the source problem. [The recorded checks](results/odd-polygon-hulls/verification/) are examples of successful output.

## Choose a check

| Command | What it checks | Requirements |
| --- | --- | --- |
| `python3 verify.py examples` | Rebuilds 671 arrangements and checks contact, separation and area numerically | Python 3.9+ |
| `python3 verify.py paper` | Compiles the paper twice and compares the extracted text with the shipped PDF | Python, pdfLaTeX, Poppler's `pdftotext` |
| `python3 verify.py lean` | Builds the pinned project, audits axioms, replays the kernel and checks the single-file proof | Python, Git, [elan](https://github.com/leanprover/elan) |
| `python3 verify.py` | Runs all three checks | All of the above |

The default downloads pinned Lean dependencies and the Mathlib cache. Reserve several gigabytes of disk space and an internet connection on the first run. With those dependencies already installed, use `python3 verify.py all --cached`. The Python scripts use only the standard library. Running the examples alone does not establish the theorem.

Progress goes to standard error. Standard output is a JSON report. A successful run has exit code zero and `"ok": true`. Check the `mode` field before interpreting a pass. The script saves detailed logs and any rebuilt PDF in `.verification/odd-polygon-hulls/`, which Git ignores.

## Check the proof manually

From this project directory, enter the Lean project and run the individual checks.

```sh
cd results/odd-polygon-hulls/lean
lake exe cache get
lake build
lake env lean Audit.lean
for f in OddHulls/*.lean; do LEAN_NUM_THREADS=1 lake env leanchecker --verbose "OddHulls.$(basename "$f" .lean)" || break; done
LEAN_NUM_THREADS=1 lake env lean Extras/ReplayRoot.lean
python3 standalone.py --check
lake env lean Extras/OddHullsStandalone.lean
```

1. Read [Audit.lean](results/odd-polygon-hulls/lean/Audit.lean) before looking at the proof. It expands the target and applies the main theorem directly. Compare the definitions of the remaining terms with [the scope review](results/odd-polygon-hulls/REVIEW.md). The audit uses the same geometric definitions as the proof.
2. Look for `OddHulls.asymptotic` and `checked_statement`. The only hypotheses on the main theorem should be `5 ≤ k` and `Odd k`. The finite lower estimate has its own size condition.
3. Expect exactly `propext`, `Classical.choice` and `Quot.sound` for each audited declaration. Treat any additional axiom or missing theorem as a failed check.
4. The kernel replay covers the 12 local modules against their imports. Each module runs in its own process, because `leanchecker` v4.36.0 crashes (exit 139) when one process replays two or more modules. The command selects every module whose name starts with its argument, so [ReplayRoot.lean](results/odd-polygon-hulls/lean/Extras/ReplayRoot.lean) replays the root module alone with the same `leanchecker` routine. The single-file export combines the same sources, so its successful compilation checks portability. It is not an independent second proof.

## Rebuild and review the note

The [LaTeX source](results/odd-polygon-hulls/paper/main.tex) embeds its TikZ figure. Use a TeX Live installation with Latin Modern, TikZ, AMS math, geometry, microtype, fancyhdr and hyperref. Open `main.tex` in a LaTeX editor, or run these commands from the repository root.

```sh
cd results/odd-polygon-hulls/paper
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

Compare the generated `main.pdf` to [paper.pdf](results/odd-polygon-hulls/paper/paper.pdf). Inspect the diagram, displayed equations, references and page breaks. Font and TeX versions can change line wrapping and text extraction. The automated test compares whitespace-separated text and checks for overfull boxes. It does not judge the layout or the reasoning. The [review guide](results/odd-polygon-hulls/REVIEW.md) covers the latter.

## Troubleshooting

- If `lake` is missing, install elan and add its bin directory to your PATH. Run Lake inside the directory containing `lean-toolchain`.
- If packages are missing, rerun without `--cached`. Keep the lockfile and toolchain pin intact.
- If memory is limited, set `LEAN_NUM_THREADS=1` when building. The verification script already applies this setting to kernel replay.
