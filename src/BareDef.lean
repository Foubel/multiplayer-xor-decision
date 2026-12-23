import CostRAMTime

/-! Address-only interpreter. Its state has no mathematical names or
types indexed by an input tree. Each closure for a subprogram comes
from a strict subterm of a fixed, finite syntax tree. -/
namespace Bits.Bare
open RAM

structure Result (α : Type) where
  mem : Raw
  out : α
  events : List Event

abbrev Prog := Raw → ℕ → Result ℕ

def start : Raw := ⟨2,fun _ => .num 0⟩

namespace Result
variable {α β : Type}

def ret (M : Raw) (x : α) : Result α := ⟨M,x,[]⟩
def thenR (r : Result α) (s : Result β) : Result β := ⟨s.mem,s.out,r.events ++ s.events⟩
def finish (r : Result α) (a : β) : Result β := ⟨r.mem,a,r.events⟩
def tick (r : Result α) (e : Event) : Result α := ⟨r.mem,r.out,e :: r.events⟩
def instr (r : Result α) := r.tick .visit
def cell (r : Result ℕ) := r.mem.read r.out
def work (r : Result α) (w : ℕ) := (r.events.map (Event.units w)).sum
def erase (r : Result ℕ) : Report := ⟨r.mem,r.out,r.events⟩
end Result

def add (M : Raw) (c : Cell) : Result ℕ :=
  ⟨⟨M.next+c.size, fun i => if i = M.next then c else M.read i⟩,M.next,[.write c]⟩

def scalar (w : ℕ) (lib : Library w) (o : Op) (M : Raw) (a b c : ℕ) : Result ℕ :=
  let net := (lib.entry o).1
  let value := net.eval (input w (M.read a).value (M.read b).value (M.read c).value)
  (add M (.num (value % 2^w))).tick (.gates o net.gates.length)

def counters (M : Raw) : List ℕ → Result (List ℕ)
  | [] => .ret M []
  | i :: is =>
    let r := add M (.num i)
    let s := counters r.mem is
    r.thenR (s.finish (r.out :: s.out))

def mapLoop (body : Prog) (M : Raw) (v : ℕ) : List ℕ → Result (List ℕ)
  | [] => .ret M []
  | i :: is =>
    let a := add M (.pair v i)
    let r := a.thenR (body a.mem a.out)
    let s := mapLoop body r.mem v is
    (r.thenR (s.finish (r.out :: s.out))).tick (.cycle 29)

def foldLoop (body : Prog) (M : Raw) (v acc : ℕ) : List ℕ → Result ℕ
  | [] => .ret M acc
  | i :: is =>
    let a := add M (.pair acc i)
    let p := add a.mem (.pair v a.out)
    let r := a.thenR (p.thenR (body p.mem p.out))
    (r.thenR (foldLoop body r.mem v r.out is)).tick (.cycle 26)

def iterLoop (body : Prog) (M : Raw) (v acc : ℕ) : ℕ → Result ℕ
  | 0 => .ret M acc
  | i+1 =>
    let p := add M (.pair v acc)
    let r := p.thenR (body p.mem p.out)
    (r.thenR (iterLoop body r.mem v r.out i)).tick (.cycle 29)

end Bits.Bare
