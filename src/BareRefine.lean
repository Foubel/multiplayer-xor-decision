import BareStraight
import BareLoops
import BareInput

namespace Bits.Bare
open RAM (Library Heap Ptr usingLibrary)
section
variable {w : ℕ} {hw : 8 ≤ w} {lib : Library w}

section
variable {a b c : P} (ha : Refines hw lib a) (hb : Refines hw lib b)
  (hc : Refines hw lib c)
include ha hb

theorem map : Refines hw lib (.map a b) := by
  intro H x v
  let r := (usingLibrary hw lib a).run v
  dsimp only [code]
  erw [ha.atPtr v,map_eq hb (r.keep v) (r.out.arr.take w) (List.length_take_le _ _)]
  rfl

include hc in
theorem fold : Refines hw lib (.fold a b c) := by
  intro H x v
  let r := (usingLibrary hw lib a).run v
  let s := (usingLibrary hw lib b).run (r.keep v)
  dsimp only [code]
  erw [ha.atPtr v,hb.atPtr (r.keep v),
       fold_eq hc (s.keep (r.keep v)) s.out ((s.keep r.out).arr.take w) (List.length_take_le _ _)]
  rfl

include hc in
theorem iter : Refines hw lib (.iter a b c) := by
  intro H x v
  let r := (usingLibrary hw lib a).run v
  let s := (usingLibrary hw lib b).run (r.keep v)
  dsimp only [code]
  erw [ha.atPtr v,hb.atPtr (r.keep v),
       iter_eq hc (s.keep (r.keep v)) s.out (min r.out.num w)]
  rfl

omit ha hb in
theorem range_eq (m : ℕ) : List.range m = List.ofFn (fun i : Fin m => i.val) := by
  apply List.ext_getElem <;> simp

theorem tab : Refines hw lib (.tab a b) := by
  intro H x v
  let r := (usingLibrary hw lib a).run v
  let m := min r.out.num w
  have hm : m ≤ w := min_le_right _ _
  let ids := List.ofFn fun i : Fin m => i.val
  have hv : ∀ j ∈ ids, j < w := by
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact lt_of_lt_of_le i.isLt hm
  let nums := RAM.counters r.heap ids hv
  have hl : (ids.map D.n).length ≤ w := by simp [ids,hm]
  dsimp only [code]
  erw [ha.atPtr v,range_eq,counters_eq r.heap ids hv,
       map_eq hb (nums.keep (r.keep v)) nums.out hl]
  rfl

end

theorem code_eq (hw : 8 ≤ w) (lib : Library w) (p : P) : Refines hw lib p := by
  induction p with
  | var | zero | one => intro H x v; rfl
  | pair _ _ ha hb => exact pair ha hb
  | left _ ha => exact left ha
  | right _ ha => exact right ha
  | «calc» o _ _ _ ha hb hc => exact compute ha hb hc o
  | idx _ _ ha hb => exact idx ha hb
  | len _ ha => exact len ha
  | tab _ _ ha hb => exact tab ha hb
  | map _ _ ha hb => exact map ha hb
  | fold _ _ _ ha hb hc => exact fold ha hb hc
  | iter _ _ _ ha hb hc => exact iter ha hb hc
  | cat _ _ ha hb => exact cat ha hb
  | single _ ha => exact single ha
  | flat _ ha => exact flat ha
  | share _ _ ha hb => exact share ha hb
  | comp _ _ ha hb => exact comp ha hb
  | choose _ _ _ ha hb hc => exact choose ha hb hc

end

theorem run_eq (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w) :
    run p w l = runRAM p w (by omega) (Wire.input l) (Wire.input_ok w l (by omega)) := by
  let a := RAM.load (RAM.start w) (Wire.input l) (Wire.input_ok w l (by omega))
  dsimp only [run,execute]
  erw [load_eq w l hw,code_eq (by omega) (RAM.prepare w) p a.out]
  rfl

#print axioms code_eq
#print axioms run_eq
end Bits.Bare
