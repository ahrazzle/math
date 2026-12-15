# Minimum convex hulls of unit disks

This archive addresses [Böröczky and Ruzsa, Conjecture 1.4 (2007)](https://doi.org/10.1007/s00454-006-1277-4). The [author version](https://www.renyi.hu/~carlos/wegner.pdf) calls it Conjecture 1.5. The paper in this archive gives a proposed resolution using the published attainment results (Böröczky and Ruzsa, Theorems 1.2 and 1.3). Lean proves the all-size lower bound and rigidity for arbitrary finite sets of real centres at distance at least 2, as well as attainment up to one million centers. The identification of the objective with hull area is the classical Steiner formula, outside Lean. At ordinary sizes the lower bound and its equality case are [Wegner's 1986 theorem](https://real-j.mtak.hu/5463/1/StudScientMath_21.pdf) (Korollar 4.4, restated as Theorem 1.1 of Böröczky and Ruzsa); the new content is the exceptional sizes and a uniform verified proof.

Start with the [eight-page proof](results/groemer-disks/paper/paper.pdf), [statement guide](results/groemer-disks/README.md) and [review record](results/groemer-disks/REVIEW.md). Read the definitions of the objective and tiling before assessing the scope of the proof.

## Reproduce

Use Python 3.9 or later, Git, elan, Bash, TeX Live with TikZ and Latin Modern, and Poppler with pdftotext. Install the toolchain and dependencies from the included pins. A new checkout requires network access for these dependencies. The archive contains no prebuilt local proofs.

```sh
cd results/groemer-disks/lean
lake exe cache get
cd ../../..
python3 -B verify.py all --result groemer-disks --replay --standalone
```

Require exit status 0, JSON `ok` true and `mode` equal to `all`. With both optional flags also require `live_replay` and `live_standalone` true. Full replay can take several minutes. The script checks the snapshot hashes when present, regenerates the witness data for comparison, checks the standalone source, recomputes numerical examples, rebuilds the note twice, builds Lean, and inspects the axiom audit. The flags additionally run Lean's module replayer and compile the combined file independently.

For a Python-only integrity and example check, run `python3 -B verify.py examples`. For a modular check without typesetting, run `python3 -B verify.py lean`. See [catalog.json](catalog.json) for the pins. This is a review snapshot. It carries no claim of publication, priority or independent mathematical endorsement.
