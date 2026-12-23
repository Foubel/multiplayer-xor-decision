import BareDef

/-! Forget all mathematical denotations, typing indices and certifications.
The operation keeps every event in order. -/
namespace Bits.Bare
open RAM
variable {w n : ℕ} {H : Heap w} {x : D} {xs : List D} {f : D → D}

def one (r : Run H n (fun J => Ptr J x)) : Result ℕ := ⟨r.heap.raw,r.out.addr,r.events⟩
def many (r : Run H n (fun J => Refs J xs)) : Result (List ℕ) :=
  ⟨r.heap.raw,r.out.ids,r.events⟩

def Agrees (p : Prog) (b : Program w n f) : Prop :=
  ∀ {H : Heap w} {x : D} (a : Ptr H x), p H.raw a.addr = one (b.run a)

end Bits.Bare
