import BareDef

/-! The only input to an execution is a bit string. Control and operands
depend solely on the finite program, word width and physical addresses.
No constructor takes a function of the input as a primitive instruction. -/
namespace Bits.Bare

open RAM (Library)

def code (w : ℕ) (lib : Library w) : P → Prog
  | .var => fun M v => (Result.ret M v).instr
  | .zero => fun M _ => (Result.ret M 0).instr
  | .one => fun M _ => (add M (.num 1)).instr
  | .pair a b => fun M v =>
    let r := code w lib a M v
    let s := code w lib b r.mem v
    (r.thenR (s.thenR (add s.mem (.pair r.out s.out)))).instr
  | .left a => fun M v =>
    let r := code w lib a M v
    (r.finish r.cell.left).instr
  | .right a => fun M v =>
    let r := code w lib a M v
    (r.finish r.cell.right).instr
  | .calc o a b c => fun M v =>
    let r := code w lib a M v
    let s := code w lib b r.mem v
    let t := code w lib c s.mem v
    let y := scalar w lib o t.mem r.out s.out t.out
    (r.thenR (s.thenR (t.thenR y))).instr
  | .idx a b => fun M v =>
    let r := code w lib a M v
    let s := code w lib b r.mem v
    let y := (s.mem.read r.out).items[min s.cell.value w]?.getD 0
    (r.thenR (s.finish y)).instr
  | .len a => fun M v =>
    let r := code w lib a M v
    (r.thenR (add r.mem (.num (min r.cell.items.length w)))).instr
  | .tab a b => fun M v =>
    let r := code w lib a M v
    let num := counters r.mem (List.range (min r.cell.value w))
    let q := mapLoop (code w lib b) num.mem v num.out
    (r.thenR (num.thenR (q.thenR (add q.mem (.array q.out))))).instr
  | .map a b => fun M v =>
    let r := code w lib a M v
    let m := mapLoop (code w lib b) r.mem v (r.cell.items.take w)
    (r.thenR (m.thenR (add m.mem (.array m.out)))).instr
  | .fold a b c => fun M v =>
    let r := code w lib a M v
    let s := code w lib b r.mem v
    let m := foldLoop (code w lib c) s.mem v s.out ((s.mem.read r.out).items.take w)
    (r.thenR (s.thenR m)).instr
  | .iter a b c => fun M v =>
    let r := code w lib a M v
    let s := code w lib b r.mem v
    let m := iterLoop (code w lib c) s.mem v s.out (min r.cell.value w)
    (r.thenR (s.thenR m)).instr
  | .cat a b => fun M v =>
    let r := code w lib a M v
    let s := code w lib b r.mem v
    let y := (s.mem.read r.out).items.take w ++ s.cell.items.take w
    (r.thenR (s.thenR (add s.mem (.array y)))).instr
  | .single a => fun M v =>
    let r := code w lib a M v
    (r.thenR (add r.mem (.array [r.out]))).instr
  | .flat a => fun M v =>
    let r := code w lib a M v
    let ids := (r.cell.items.take w).flatMap (fun i => (r.mem.read i).items.take w)
    (r.thenR (add r.mem (.array ids))).instr
  | .share a b => fun M v =>
    let r := code w lib a M v
    let s := add r.mem (.pair v r.out)
    (r.thenR (s.thenR (code w lib b s.mem s.out))).instr
  | .comp a b => fun M v =>
    let r := code w lib a M v
    (r.thenR (code w lib b r.mem r.out)).instr
  | .choose a b c => fun M v =>
    let r := code w lib a M v
    if r.cell.value = 0 then (r.thenR (code w lib b r.mem v)).instr
    else (r.thenR (code w lib c r.mem v)).instr

def loadBits (l : List Bool) : Result ℕ :=
  let ids := counters start (l.map Bool.toNat)
  ids.thenR (add ids.mem (.array ids.out))

def execute (p : P) (w : ℕ) (l : List Bool) : Result ℕ :=
  let a := loadBits l
  a.thenR (code w (RAM.prepare w) p a.mem a.out)

def run (p : P) (w : ℕ) (l : List Bool) : Report :=
  (execute p w l).erase

end Bits.Bare
