import FinalResults

/-! Emit the actual Lean module search result for each transitive import.
The offline build records module names and digests, omitting machine paths. -/
set_option maxHeartbeats 0 in
run_meta do
  let env ← Lean.getEnv
  for mod in env.header.moduleNames do
    let path ← Lean.findOLean mod
    IO.println s!"{mod}\t{path}"
