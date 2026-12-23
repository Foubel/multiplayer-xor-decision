import FinalResults
import Lean

/-! Enumerate theorem records by their defining local module. The Python
driver checks the module list and compares this output to the export list.
This command neither declares nor proves anything in the library. -/
open Lean

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getNumParts == 1 then
      IO.println s!"module\t{mod}"
      for ci in data.constants do
        if let .thmInfo info := ci then
          let n := info.name
          if !n.isInternal && !isPrivateName n then
            IO.println s!"theorem\t{mod}\t{n}"
