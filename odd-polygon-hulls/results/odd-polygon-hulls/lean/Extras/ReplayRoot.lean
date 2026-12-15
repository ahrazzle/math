import LeanChecker

/-! Kernel replay of the root module `OddHulls` alone, with the toolchain's own
`replayFromImports` from `leanchecker`. The `leanchecker` command line selects
every module whose name starts with its argument, so `leanchecker OddHulls`
replays all modules in one process, and v4.36.0 crashes when one process
replays two or more modules. Run with `lake env lean Extras/ReplayRoot.lean`. -/

open Lean

#eval show IO Unit from do
  initSearchPath (← findSysroot)
  unsafe replayFromImports `OddHulls
  IO.println "replaying OddHulls"
