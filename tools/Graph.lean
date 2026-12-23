import FinalResults
import Lean

/-! Inspect type and value dependencies in the elaborated library.
A separate kernel replay checks the terms. This command is a reading aid. -/
open Lean

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getNumParts == 1 then
      for ci in data.constants do
        let n := ci.name
        let kind := match ci with
          | .thmInfo _ => "thm"
          | .inductInfo _ => "ind"
          | .ctorInfo _ => "ctor"
          | .axiomInfo _ => "axiom"
          | .opaqueInfo _ => "opaque"
          | .recInfo _ => "rec"
          | _ => "def"
        let range? ← if n.isInternal || isPrivateName n then pure none else findDeclarationRanges? n
        let line := match range? with
          | some r => r.range.pos.line
          | none => 0
        let mut deps := #[]
        for x in ci.getUsedConstantsAsSet do
          if let some idx := env.getModuleIdxFor? x then
            if (env.header.moduleNames[idx.toNat]!).getNumParts == 1 then
              deps := deps.push x.toString
        IO.println (String.intercalate "\t" ([mod.toString,kind,n.toString,toString line] ++ deps.toList))
