# Reviewing the small-volume claims

Start with pp. 58–62 and 65–66 of the source. The necessary ingredients are the planar defect identity, Lemma L, the small-values theorem and the exclusion of m = 7. In particular, the paper invokes the exclusion of 7 to rule out a hole when m = 13. The layer occupied by the added point is a rectangle or a once-clipped rectangle after filling, which preserves connectivity.

## Checks for a mathematical reviewer

1. In Sections 2–3 check both the single-change interpolation and the distinction between a clipped hull and a rectangular hull containing a missing cell.
2. In Section 4 verify that the two marks are global across layers. A single missing triple may receive both marks. Projection of a path guarantees at least one mark on every proper layer.
3. In Sections 5–8 count each run's mixed term once. The nonnested case of Section 7 allows one area gain to equal a half. The last equality cases are contradicted by convexity of minimum support or concavity of maximum support.
4. The assertion about thickness concerns the smallest bounding box. The constructions in Section 9 prove existence, without implying that arbitrary cell deletions work.

## Reproduction and scope

The source of truth for the formal statement is `lean/Audit.lean`. The definitions use integer triples, face steps of Manhattan length one and the reflexive transitive closure. The two finite sets of holes use coordinate values occurring in the corresponding perpendicular slices. The theorem does not assume any hull formula. The geometric reduction from defect to at most one hole per direction is on paper.

The thickness-two test checks all connected configurations with n ≥ 5 and the indicated exact bounding boxes, identifying only the swap of the two layers during computation and restoring multiplicities. It uses integer twice-areas and the exact two-slab interpolation. Its total is 316,343 labelled configurations. Counts include sizes outside some conjecture ranges, while assertions enforce the stated hypotheses.

The second test handles the exact 3 × 3 × 3 box. It uses the necessary D ≤ 3 in each direction, follows with an exact support-plane and signed-pyramid computation on the actual cube vertices, and checks 576 symmetry classes representing 23,070 labelled sets. Neither finite check establishes the unrestricted theorem. The saved JSON files are expected results.
