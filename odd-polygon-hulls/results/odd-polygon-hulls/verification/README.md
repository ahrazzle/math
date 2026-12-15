# Verification record

These records come from Lean v4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The Lean checks ran with `python3 verify.py lean --cached`, with a downloaded Mathlib cache. Lean compiled the local modules from source. The paper and example checks ran separately with `python3 verify.py paper` and `python3 verify.py examples`. Both passed. The [report](report.json) is the output of the Lean run: it records the selected result, exact pins, completed checks and axiom set.

| Record | Evidence |
| --- | --- |
| [Build](build.txt) | The Lake build and main theorem's axiom report |
| [Audit](audit.txt) | The geometric definitions, theorem signature and axiom dependencies |
| [Replay](replay.txt) | The local modules replayed by Lean's kernel, one process per module |
| [Single file](standalone.txt) | Separate elaboration of the combined Lean source |
| [Examples](examples.txt) | Area calculations and the count of passing cases |

The paper check compiles [main.tex](../paper/main.tex) twice and compares the extracted text with that of the [included PDF](../paper/paper.pdf). The manuscript and the formal development have the same leading coefficient. [REVIEW.md](../REVIEW.md) explains differences in the proof.

These records document a local run. Use the [reproduction instructions](../../../VERIFY.md) to check the sources directly.
