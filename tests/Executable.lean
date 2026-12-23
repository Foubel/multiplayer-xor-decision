import Lean.Compiler.IR
import SizeExtract
import BareFixed
import CycBinary
import CycSearchQuery
import CycSearchReport
import TapeBitGames
import CycParseData
import BWHDecision
import Support
import LatDecision
import LiftAny
import EraseDecision

/-! Inspect the compiled declarations in the imported modules, without
executing either the dimension bound or the full-width RAM program. -/

namespace ExecutionAudit
open Lean

def groups : List (String × Bool × Array Name) := [
  ("Search/Wire", false, #[`XG.Search.run, `XG.Search.probe, `XG.Search.algorithm,
    `XG.decideXor, `XG.Wire.decideRaw, `XG.Wire.decideCode, `XG.Wire.encodeGame,
    `XG.Wire.inspectCert, `XG.Wire.attempt]),
  ("Extract", false, #[`XG.Size.Check.first, `XG.Size.extract, `XG.Size.refutation,
    `XG.Size.report, `XG.Size.mass, `XG.Size.amplitude, `XG.Size.probability,
    `XG.Size.permEntry, `XG.Size.projectEntry]),
  ("Bounded", false, #[`XG.Size.search, `XG.Size.produce]),
  ("Modular", true, #[`XG.RatPoly.Fast.solve, `XG.RatPoly.decision]),
  ("BWH/support", false, #[`XG.BWH.unsigned, `XG.BWH.memberCode,
    `XG.Support.decideCode]),
  ("Cyclic", false, #[`XG.Cyclic.Code.Check.first, `XG.Cyclic.Code.encodeGame,
    `XG.Cyclic.Code.decideCode, `XG.Cyclic.Code.decideRaw, `XG.Cyclic.Code.report,
    `XG.Cyclic.Code.extract, `XG.Cyclic.Code.refutation, `XG.Cyclic.Code.reportCode,
    `XG.Cyclic.Code.extractCode, `XG.Cyclic.Parse.Decoder.parse]),
  ("Born", false, #[`XG.Cyclic.Code.born]),
  ("Bit stream", false, #[`XG.Stream.xorBits, `XG.Stream.modBits,
    `XG.Tape.read, `XG.Tape.write]),
  ("Lattice", true, #[`XG.Lat.family, `XG.Lat.pointedFamily, `XG.Lat.member,
    `XG.Lat.coefficients, `XG.Lat.pointedMember]),
  ("Lift", false, #[`XG.LiftRun.run, `XG.LiftRun.depth, `XG.LiftRun.test,
    `XG.LiftRun.solve, `XG.LiftRun.solveCode, `XG.LiftRun.checked]),
  ("LiftTwo", false, #[`XG.LiftRun.acceptsTwo, `XG.LiftRun.solveTwo, `XG.LiftRun.codeTwo]),
  ("LiftAll", false, #[`XG.LiftRun.solveAny, `XG.LiftRun.anyCode, `XG.LiftRun.negAt,
    `XG.LiftRun.Race.liftWord, `XG.LiftRun.Race.reject]),
  ("Marked", false, #[`XG.Marked.solve, `XG.Marked.solveCode, `XG.Marked.Rep.solve,
    `XG.Marked.Rep.code, `XG.Marked.stage, `XG.Marked.check, `XG.Marked.Rep.stage]),
  ("Query", false, #[`XG.Lat.Query.answer, `XG.Lat.Query.queryCode,
    `XG.Lat.Query.acceptsCode, `XG.Lat.Query.represent]),
  ("CyclicMatrix", true, #[`XG.Cyclic.decision, `XG.Cyclic.fast]),
  ("CyclicBare", true, #[`XG.Cyclic.Compile.execute]),
  ("Bare", true, #[`Bits.Bare.answer, `Bits.Bare.execute, `XG.RatPoly.Compile.execute])]

def primitives : List Name := [
  `Nat.add, `Nat.sub, `Nat.mul, `Nat.div, `Nat.divExact, `Nat.mod, `Nat.pow, `Nat.powMod,
  `Nat.gcd, `Nat.land, `Nat.log2, `Nat.shiftLeft, `Nat.shiftRight, `Nat.decEq, `Nat.decLe, `Nat.decLt,
  `Int.add, `Int.sub, `Int.mul, `Int.divExact, `Int.neg, `Int.natAbs, `Int.ofNat,
  `Int.decEq, `Int.decLe, `Int.decLt, `USize.add, `USize.sub, `USize.ofNat, `USize.decEq,
  `Array.emptyWithCapacity, `Array.getInternalBorrowed, `Array.mk, `Array.mkEmpty,
  `Array.push, `Array.size, `Array.toList, `Array.uget, `Array.ugetBorrowed]

def compiled (env : Environment) (n : Name) : CoreM IR.Decl := do
  let some d := IR.findEnvDecl env n | throwError "missing compiled body for {n}"
  return d

def reachable (env : Environment) (roots : Array Name) : CoreM NameSet := do
  let mut seen : NameSet := {}
  let mut todo := roots
  for _ in [:100000] do
    let some n := todo.back? | return seen
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let d ← compiled env n
    if isNoncomputable env n || ["Classical.", "panic", "XG.lifting", "XG.Size.dim",
        "XG.Cyclic.dim", "XG.Cyclic.Code.construct", "XG.Cyclic.Code.Check.halts", "XG.Size.construct", "XG.Size.Realize.", "XG.Size.Check.halts"].any
        (fun s => n.toString.contains s) then
      throwError "unexpected reference to {n}"
    if let .extern _ _ _ a := d then
      let [.standard `all symbol] := a.entries | throwError "unexpected external link {n}"
      unless primitives.contains n && symbol.startsWith "lean_" do
        throwError "unapproved external primitive {n}"
    todo := todo ++ IR.collectUsedDecls env [d]
  throwError "IR traversal exceeded the safety limit"

run_meta do
  let env ← getEnv
  let mut all : NameSet := {}
  for (label,usesGrid,roots) in groups do
    let seen ← reachable env roots
    unless seen.contains `XG.Grid.bound == usesGrid do
      throwError "unexpected bound dependency for {label}"
    if label == "Extract" && (seen.contains `XG.Size.Enum.paints ||
        !seen.contains `XG.Size.Visit.atSize || !seen.contains `XG.Size.Check.reject) then
      throwError "unexpected certificate search"
    if label == "Bare" && (seen.contains `XG.RatPoly.decideAt ||
        !seen.contains `XG.RatPoly.Compile.program) then
      throwError "unexpected compiler dependency"
    if label == "Cyclic" && (seen.contains `XG.Cyclic.Code.Enum.paints ||
        !seen.contains `XG.Cyclic.Code.Visit.atSize || !seen.contains `XG.Cyclic.Code.Check.reject) then
      throwError "unexpected cyclic certificate search"
    if label == "CyclicBare" && (seen.contains `XG.Cyclic.decideAt ||
        !seen.contains `XG.Cyclic.Compile.program) then
      throwError "unexpected cyclic compiler dependency"
    for n in seen do all := all.insert n
    logInfo m!"{label} checked {seen.toList.length} IR declarations"
  let ext := all.toList.filter (isExtern env)
  logInfo m!"Checked {all.toList.length} distinct declarations, including {ext.length} primitives"
  -- Check erasure of the existence and validity arguments at the interface.
  for (n,mask) in [(`Nat.find, "101"), (`XG.LiftRun.run, "00000011"), (`XG.LiftRun.anyCode, "0"), (`XG.Search.run, "000001"),
      (`XG.Search.algorithm, "100000"), (`XG.decideXor, "00000"),
      (`XG.Size.Check.first, "01"), (`XG.Size.extract, "0"), (`XG.Size.report, "0"),
      (`XG.RatPoly.Fast.solve, "00000"), (`XG.RatPoly.Compile.execute, "00")] do
    let d ← compiled env n
    let m := String.ofList (d.params.toList.map fun p => if p.ty.isErased then '1' else '0')
    unless m == mask do throwError "unexpected erased parameters for {n}"
  -- Logical dependencies include the proof of termination even though
  -- the generated search loop uses only the decidable predicate.
  unless (← collectAxioms `XG.Size.extract).contains `Classical.choice &&
      !(← collectAxioms `Nat.find).contains `Classical.choice do
    throwError "unexpected logical dependencies for the controls"
  -- Controls for a real bound dependency and a genuinely noncomputable state.
  let d ← compiled env `XG.Size.construct
  unless (IR.collectUsedDecls env [d]).contains `XG.Size.dim do
    throwError "failed to detect the bound in construct"
  unless isNoncomputable env `XG.Size.Realize.state &&
      (IR.findEnvDecl env `XG.Size.Realize.state).isNone do
    throwError "negative control failed"

open XG

def check {m : ℕ} (q : Table 1 m 1) (t : Targets m) (b : Bool) : IO Unit := do
  let r := Wire.pack q t
  unless Search.probe q t 2 == some b && decideXor q t == b &&
      Wire.decideCode (Wire.encodeGame q t) == b && RatPoly.Fast.solve q t == b &&
      (Size.report r).1.isSome == b && (Size.extract r).isSome == b do
    throw (IO.userError "inconsistent decision")

#eval show IO Unit from do
  check (m := 1) (fun _ _ => 0) (fun _ => 1) true
  check (m := 2) (fun _ _ => 0) (fun j => j) false
  let p : Bits.P := .calc .eq (.len .var) .one .zero
  unless !Bits.Bare.answer p 8 1 [] && Bits.Bare.answer p 8 1 [true] do
    throw (IO.userError "wrong reply for the length test")
  IO.println "Two decisions and two Bare replies passed"

end ExecutionAudit

