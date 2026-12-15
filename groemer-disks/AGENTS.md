# Reviewing the disk result

Read catalog.json, the result README and REVIEW.md. Compare the Lean definitions with the original formulation before describing a theorem as verified. Distinguish the all-size lower bound, the geometric implication at equality, the bounded attainment theorem and the all-size implication using an earlier result.

Run the verification command in the root README. Inspect stdout as JSON and require a successful exit. Check live flags when repeating replay or standalone compilation. SHA256SUMS identifies this exact release. Keep an unchanged copy, then develop in a separate working copy without the snapshot manifest. Do not carry archived verification claims over to edited sources.

Make edits in the modular Lean files. Keep the pins. Never introduce proof holes, new axioms or a trusted computational shortcut. Regenerate Witnesses.lean via checks/generate.py and the combined file via lean/standalone.py. Rebuild the note twice and inspect each page. If statement names or coverage change, update the audit, verification script, catalog and review together. This archive grants no authorization to publish.
