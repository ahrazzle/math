# Convex hulls of odd regular polygons

[Read on shishirpai.com](https://shishirpai.com/math/odd-polygon-hulls) · [Read the paper](results/odd-polygon-hulls/paper/paper.pdf) · [Inspect the theorem](results/odd-polygon-hulls/lean/Audit.lean) · [Verify locally](VERIFY.md) · [Agent instructions](AGENTS.md)

## How much area can connected pentagons enclose?

Join congruent regular polygons along whole sides, without overlapping their interiors. Stretch a rubber band around them. For a fixed odd number of sides, how fast can the enclosed area grow with the number of polygons?

![Zigzags of 17 pentagons and 23 heptagons. Joining the side midpoints gives five and seven straight runs respectively.](results/odd-polygon-hulls/paper/zigzags.svg)

The dashed line follows the centers. The green line joins successive **shared-side midpoints**. Even when the arrangement branches, these midpoints can be joined by a tree with just $n-2$ edges. Oddness forces every edge to be shorter than the distance between adjacent centers. The square of that length saving closes the gap in the area bound.

## Results

| Problem | Result | Formal verification | Review |
| --- | --- | --- | --- |
| [Convex hulls of regular odd polygons](results/odd-polygon-hulls/) | Sharp leading coefficient for every fixed odd $k \ge 5$ | [Both bounds and the asymptotic theorem](results/odd-polygon-hulls/lean/OddHulls.lean) | Unrefereed |

The [source conjecture](https://arxiv.org/abs/2612.18485v1) is due to Sascha Kurz. The [scope review](results/odd-polygon-hulls/REVIEW.md) explains the model, the remaining finite problem, and the additional paper-only results.

## Reproduce

With Python 3.9+, Git, Lean's [elan](https://github.com/leanprover/elan), a TeX installation and Poppler available, run from this directory.

```sh
python3 verify.py
```

For a quick numerical check with Python alone, use `python3 verify.py examples`. The [verification guide](VERIFY.md) covers the individual commands, dependencies and expected outputs. The [catalog](catalog.json) locates the source files and pins for each result.

Each result directory contains a LaTeX manuscript, a self-contained Lean project, examples and a review of what the formal statement represents. The proof and formalization were produced with the AI system Astra 6.3. The [credits](results/odd-polygon-hulls/README.md#credits) identify prior work and adapted code. Kernel verification and independent mathematical review are recorded separately.

The collection layout draws on [Cinna Davis’s solved conjectures](https://github.com/1337isnot1337/solved-conjectures), [OpenAI’s mathematics archive](https://github.com/openai/math), and [Anthropic’s formal mathematics projects](https://github.com/anthropics/formal-math).
