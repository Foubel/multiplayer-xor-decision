import CycDef
import WirePrimBase

/-! A cyclic instance is represented by six untyped fields, in order
k, m, n, r, question rows, target residues. The construction of
the primitive-recursive code is independent of the bit-cost model. -/
namespace XG.Cyclic.Code

abbrev Raw := ℕ × ℕ × ℕ × ℕ × List (List ℕ) × List ℕ

variable {k m n r : ℕ}

def pack (q : Table k m n) (t : Targets m r) : Raw :=
  (k, m, n, r, List.ofFn (fun i => List.ofFn (fun e => (q i e).val)),
    List.ofFn (fun e => (t e).val))

def encodeGame (q : Table k m n) (t : Targets m r) : ℕ := Encodable.encode (pack q t)

variable (a : Raw)

def modulus : ℕ := a.2.2.2.1
def entries : List ℕ := a.2.2.2.2.2
def label (e : ℕ) : ℕ := (entries a).getD e 0

/-- Only the question rows and the number of targets are needed by
the common tests of shape, projections and coordinate updates. -/
def base : Wire.Raw :=
  (a.1, a.2.1, a.2.2.1, a.2.2.2.2.1, (entries a).map fun _ => false)

def OK : Prop :=
  2 ≤ modulus a ∧ Wire.OK (base a) ∧ ∀ x ∈ entries a, x < modulus a

instance : Decidable (OK a) := by unfold OK; infer_instance

theorem nz (h : OK a) : NeZero (modulus a) := ⟨by have := h.1; omega⟩

def table (h : OK a) : Table a.1 a.2.1 a.2.2.1 := Wire.table (base a) h.2.1
def target : Targets a.2.1 (modulus a) := fun e => (label a e : ZMod (modulus a))

theorem label_lt (h : OK a) (e : Fin a.2.1) : label a e < modulus a := by
  have he : (entries a).length = a.2.1 := by
    simpa only [base, List.length_map] using h.2.1.2.1
  have hh : e.val < (entries a).length := he.symm ▸ e.isLt
  rw [label, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
  exact h.2.2 _ (List.getElem_mem _)

theorem target_val (h : OK a) (e : Fin a.2.1) : (target a e).val = label a e := by
  rw [target, ZMod.val_natCast, Nat.mod_eq_of_lt (label_lt a h e)]

variable (q : Table k m n) (t : Targets m r)

theorem base_pack : base (pack q t) = Wire.pack q (fun _ => 0) := by
  simp only [base, entries, pack, Wire.pack, List.map_ofFn, Function.comp_def, Wire.bit_zero]

theorem pack_ok (hr : 2 ≤ r) : OK (pack q t) := by
  let : NeZero r := ⟨by omega⟩
  refine ⟨hr, ?_, ?_⟩
  · rw [base_pack]
    exact Wire.pack_ok _ _
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ZMod.val_lt (t i)

theorem table_pack (h : OK (pack q t)) : table (pack q t) h = q := by
  funext i e
  apply Fin.ext
  exact Wire.ask_pack q (fun _ => 0) i e

theorem target_pack [NeZero r] : target (pack q t) = t := by
  funext e
  change Fin m at e
  change (((List.ofFn fun e => (t e).val).getD e.val 0 : ℕ) : ZMod r) = t e
  rw [Wire.get_ofFn, ZMod.natCast_zmod_val]

namespace PR
open Primrec

theorem modulusP : Primrec modulus := fst.comp (snd.comp (snd.comp snd))

theorem entriesP : Primrec entries := snd.comp (snd.comp (snd.comp (snd.comp snd)))

theorem labelP : Primrec₂ label :=
  Primrec₂.mk <| (list_getD 0).comp (entriesP.comp fst) snd

theorem baseP : Primrec base := by
  unfold base
  exact fst.pair ((fst.comp snd).pair ((fst.comp (snd.comp snd)).pair
    ((fst.comp (snd.comp (snd.comp (snd.comp snd)))).pair
      (list_map entriesP (const false).to₂))))

theorem okP : PrimrecPred OK := by
  unfold OK
  refine .and (nat_le.comp (const 2) modulusP) (.and (Wire.PR.okP.comp baseP) ?_)
  apply Wire.PR.allIn entriesP
  exact nat_lt.comp snd (modulusP.comp fst)

end PR

end XG.Cyclic.Code
