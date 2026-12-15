# Working with this repository

The repository holds three independent projects: `odd-polygon-hulls/`, `groemer-disks/` and `math-sprint/`. Each has its own `AGENTS.md`, `catalog.json`, verification script, pinned Lean toolchain and documentation. Read the project's `AGENTS.md` before editing it, and run its commands from that project directory.

- Keep every project and every result independently buildable. Do not share build directories, style files or scripts across projects.
- Reject `sorry`, `admit`, new axioms, `native_decide` and any weakening of a stated theorem. A Lean build does not decide whether a formal statement matches the paper; compare them by hand.
- Papers use one house style: `article` class, 11pt, letter paper, 1 inch margins, Latin Modern, `amsthm` environments, an abstract, numbered sections, a numeric bibliography, the author line "Shishir Pai", and a title footnote stating that the proofs and the Lean formalization were produced with the AI system Astra 6.3. Build `paper/main.tex` twice, inspect every page, keep the log free of overfull boxes and undefined references, and update the bundled PDF.
- After any change to a project, regenerate its `SHA256SUMS` (where present) and its verification records, and say which checks you ran.
- Use concise conventional commits. Keep machine-local paths, caches and build output out of version control.
