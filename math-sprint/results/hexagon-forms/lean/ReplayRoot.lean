import LeanChecker

-- Select the root by exact name. Submodules run separately in replay.sh.
#eval show IO Unit from do
  Lean.initSearchPath (← Lean.findSysroot)
  unsafe replayFromImports `HexagonForms
  IO.println "replaying HexagonForms"
