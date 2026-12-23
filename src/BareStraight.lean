import BareErase
import BareCode

/-! Agreement for ordinary instructions. Both sides return exactly
the same memory, pointer and cost events, with no change of order. -/
namespace Bits.Bare
open RAM (Library Heap Ptr usingLibrary)
variable {w : ℕ} (hw : 8 ≤ w) (lib : Library w)

def Refines (a : P) := Agrees (code w lib a) (usingLibrary hw lib a)

variable {hw lib} {a b c : P} (ha : Refines hw lib a) (hb : Refines hw lib b)
  (hc : Refines hw lib c)

theorem Refines.atPtr (ha : Refines hw lib a)
    {H : Heap w} {x : D} (v : Ptr H x) :
    code w lib a H.raw v.addr = one ((usingLibrary hw lib a).run v) :=
  ha v

include ha

theorem left : Refines hw lib (.left a) := by
  intro H x v
  dsimp only [code]
  erw [ha.atPtr v]
  rfl

theorem right : Refines hw lib (.right a) := by
  intro H x v
  dsimp only [code]
  erw [ha.atPtr v]
  rfl

theorem len : Refines hw lib (.len a) := by
  intro H x v
  dsimp only [code]
  erw [ha.atPtr v]
  rfl

theorem single : Refines hw lib (.single a) := by
  intro H x v
  dsimp only [code]
  erw [ha.atPtr v]
  rfl

theorem flat : Refines hw lib (.flat a) := by
  intro H x v
  dsimp only [code]
  erw [ha.atPtr v]
  rfl

include hb in
theorem pair : Refines hw lib (.pair a b) := by
  intro H x v
  let r := (usingLibrary hw lib a).run v
  dsimp only [code]
  erw [ha.atPtr v,hb.atPtr (r.keep v)]
  rfl

include hb in
theorem idx : Refines hw lib (.idx a b) := by
  intro H x v
  let r := (usingLibrary hw lib a).run v
  dsimp only [code]
  erw [ha.atPtr v,hb.atPtr (r.keep v)]
  rfl

include hb in
theorem cat : Refines hw lib (.cat a b) := by
  intro H x v
  let r := (usingLibrary hw lib a).run v
  dsimp only [code]
  erw [ha.atPtr v,hb.atPtr (r.keep v)]
  rfl

include hb in
theorem share : Refines hw lib (.share a b) := by
  intro H x v
  let r := (usingLibrary hw lib a).run v
  let s := RAM.pair (r.keep v) r.out
  dsimp only [code]
  erw [ha.atPtr v,hb.atPtr s.out]
  rfl

include hb in
theorem comp : Refines hw lib (.comp a b) := by
  intro H x v
  let r := (usingLibrary hw lib a).run v
  dsimp only [code]
  erw [ha.atPtr v,hb.atPtr r.out]
  rfl

include hb hc in
theorem compute (o : Op) : Refines hw lib (.calc o a b c) := by
  intro H x v
  let r := (usingLibrary hw lib a).run v
  let s := (usingLibrary hw lib b).run (r.keep v)
  dsimp only [code]
  erw [ha.atPtr v,hb.atPtr (r.keep v),hc.atPtr (s.keep (r.keep v))]
  rfl

include hb hc in
theorem choose : Refines hw lib (.choose a b c) := by
  intro H x v
  let r := (usingLibrary hw lib a).run v
  dsimp only [code]
  erw [ha.atPtr v,hb.atPtr (r.keep v),hc.atPtr (r.keep v)]
  split
  · rename_i h; change r.out.num = 0 at h
    unfold r at h
    simp only [usingLibrary,RAM.Program.choose,dite_eq_left h]
    rfl
  · rename_i h; change ¬r.out.num = 0 at h
    unfold r at h
    simp only [usingLibrary,RAM.Program.choose,dite_eq_right h]
    rfl

end Bits.Bare
