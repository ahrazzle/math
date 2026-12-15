# Optimal lattice packings through the second edge threshold

[7-page paper](paper/paper.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/Lattice.lean) · [Witness generator](checks/frames.py) · [120-site comparison](checks/sharp.py) · [Verification](verification.txt)

**Scope.** For n ≥ 3, all centers must lie in a translate of a planar lattice whose shortest nonzero vector is at least two. The full-lattice assumption matters. For arbitrary separated centers see [Supplement V](../branch/README.md).

## Proposed exact formula

Write L = ⌈√(12n−3)⌉−3 and Dₖ = (k+3)²+3−12n. For r = 6t+u, 0 ≤ u < 6, put T(r) = (t+1)(3t+u). Let rₖ be the largest r ≥ 0 with 12T(r) ≤ Dₖ. Set a = 2ρ−√3 and δ = (4−2√3)ρ−√3. For

**3/2+√3 ≤ ρ ≤ G = √3 / (2(1+√3−√7)) ≈ 10.03511537**

the proposed minimum of area(C+ρB), for unit disk B and center hull C, is

**πρ² + 2√3(n−1) + minₖ (ak − δrₖ)**

where L ≤ k ≤ 2L and 5(k−L) ≤ rₖ−r_L. The paper includes the lower range and all equality conditions. The geometric strategy is to sort the boundary into six axial directions and six intermediate directions, then bound the number of diagonal steps by counting sites in six corner cuts. Above G even n = 120 admits a better hull than every triangular lattice hull confined to the first two primitive lengths.

[Schürmann 2000](https://ftp.gwdg.de/pub/EMIS/journals/BAG/vol.41/no.2/3.html) gives the triangular lattice reduction and the earlier bound up to 3.232… . [Schürmann 2002](https://doi.org/10.1007/s00454-002-0747-6) gives the upper parameter in a different result on unrestricted optimization. These constants have a published history. The full formula is a proposal for independent review. No priority claim is made.

## Reproduce

Use Python 3.9+, Bash, pdfLaTeX with TikZ, pdftotext, diff, Lean 4.36.0 and the parent Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory run

```sh
(cd ../lean && lake exe cache get)
bash verify.sh
python3 -B checks/frames.py 120 10
python3 -B checks/frames.py 121 9.5
```

The generator accepts an integer n and an exact rational parameter in the interval above. It returns minimizing indices and a polygon witness for each. Map a vertex (i,j) to (2i+j, √3 j) and take every lattice site in the polygon. The perimeter array gives coefficients of 1 and √3. See the [sample output](checks/example.json).

The finite proof constructs and validates every required witness with k < 480. Check for 361,965 pairs and no errors. [sharp.py](checks/sharp.py) independently takes two explicit 120-point sets and computes their hulls, areas, separations and edge counts. Compare [sharp.json](checks/sharp.json). The two costs differ by √3−2ρ(1+√3−√7).

The nine Lean theorems verify the primitive price and its equality conditions, the bound eliminating remote indices, space for the large hexagons and the sharpness inequalities. The polygon construction, Pick and sorting arguments, finite enumeration and global minimization are paper or external code steps. The Lean file imports only Mathlib. Run `(cd ../lean && lake env lean ../lattice/lean/Lattice.lean)` for the axiom audit. The complete proof is not formalized.
