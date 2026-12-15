# Reviewing the research snapshot

Start with [README.md](README.md) and [catalog.json](catalog.json). Each result has its own source question, statement, formal scope and dependencies. Read the result's README and REVIEW before editing. These files are a standalone companion to the [math collection](https://github.com/mgpai22/math). Keep the collection's existing files when integrating.

## Rebuild one result

Use the dependencies in the [root reproduction guide](README.md#reproduction). For the disk result the commands from the root are

```sh
(cd results/groemer-disks/lean && lake exe cache get)
python3 -B verify.py all --result groemer-disks > local-disk-report.json
python3 - <<'PY'
import json
r = json.load(open('local-disk-report.json'))
assert r['ok'] and r['mode']=='all'
assert set(r['results'])=={'groemer-disks'}
print(r['results']['groemer-disks']['lean']['scope'])
PY
```

Require a zero exit code from the verifier before interpreting the report. A partial report from checks, lean or paper covers that mode alone. For the complete suite run `python3 -B verify.py all` after fetching the dependencies of every result. Compare the included [verification.json](verification.json) with the local output. A changed PDF hash calls for checking the source and both PDFs. The verifier rebuilds twice and compares extracted text with the bundled PDF.

## Mathematical review

1. Check the original paper and version cited by the result. Compare quantifiers, equality cases, normalizations and small-size exclusions. The [progress log](PROGRESS.md) is chronological and earlier entries may be superseded.
2. Inspect the definitions in the canonical Lean modules, the main theorem statement and Audit.lean. In particular, check the content of hypotheses that package geometry, counting or incidence. An axiom audit does not establish that every configuration supplies those hypotheses.
3. Keep the pinned toolchain and Mathlib revision. Do not introduce proof holes, external axioms or unreviewed trusted computation. Run the extra standalone and replay checks listed in the result README when present. Regenerate a bundled Lean source from its modules using standalone.py.
4. For a manuscript edit build paper/main.tex twice with job name paper, inspect every page, and update paper/paper.pdf. Regenerate any supporting example referenced in the text and check its coordinates or counts independently.
5. Keep proofs, finite exhaustive searches and sample-based tests clearly distinguished. Record exactly which claims are established in Lean, which are paper arguments, and any failed or skipped checks. Keep temporary files, packages and build directories outside the source archive.

The disk paper's strongest formal statement about general walks is `GroemerDisks.Plane.coordinates`. The 121-center construction, doubled recovery window and radius results have different formal scopes. See [the review guide](results/groemer-disks/REVIEW.md).
