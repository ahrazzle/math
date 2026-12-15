# Working with this collection

## Orientation

Read [catalog.json](catalog.json) for the result ID, toolchain, source question and declaration. The paths inside each catalog entry are relative to `results/<id>/`. Begin with the entry's `README.md` and `REVIEW.md` before editing any code or claims. Keep every result independently buildable.

## Verification

Run from this project directory (`odd-polygon-hulls/`) with Python 3.9+, Git, elan, TeX Live and Poppler installed.

```sh
python3 verify.py all --result odd-polygon-hulls
```

- Parse stdout as JSON. Require exit code zero, `ok == true`, and `mode == "all"` for a full pass. For partial checks report the mode explicitly. See [VERIFY.md](VERIFY.md) for failure handling.
- Inspect `lean/Audit.lean` and the model definitions when reviewing a mathematical change. Reject `sorry`, `admit`, new axioms and any weakening of the intended statement. A successful build does not decide whether the formal statement matches the source.
- Keep `lean/OddHulls/` and `lean/OddHulls.lean` as the canonical proof. After edits run `python3 standalone.py` from the Lean directory, then `python3 standalone.py --check`. Preserve the adapted code's MIT attribution.
- For manuscript changes, rebuild twice from `paper/main.tex`, inspect all pages, and update `paper/paper.pdf`. Regenerate the README diagram with `python3 -B checks/figure.py` from the result directory. Explain any difference between the formal and manuscript estimates in `REVIEW.md`.
- Record the exact commit or file set, commands, toolchain, theorem, axiom set, checks that passed and anything skipped. Keep machine-local paths, caches and transient build output out of version control.

## Publishing

Use concise conventional commits, for example `feat: add odd polygon hull theorem` or `docs: explain verification scope`.Check the staged files and destination before any authorized push. Preserve the distinction between a Lean check and peer review. The structural observations in §5 are paper-only.
