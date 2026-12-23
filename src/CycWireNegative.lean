import CycWireTable
import WirePrimNegative

/-! A negative witness is a signed list of clause indices. Its score
is computed by a sum of natural numbers and one final reduction
modulo the input modulus. -/
namespace XG.Cyclic.Code
open Wire (Word erase)
variable (a : Raw)

def amount (u : ℕ × Bool) :=
  if u.2 then label a u.1 else modulus a - label a u.1

def total (l : Word) : ℕ := l.foldr (fun u b => amount a u + b) 0

def Negative (l : Word) : Prop :=
  (∀ u ∈ l, u.1 < a.2.1) ∧ total a l % modulus a ≠ 0 ∧
  ∀ i < a.1, FreeGroup.reduce (Wire.read (base a) l i) = []

instance (l : Word) : Decidable (Negative a l) := by
  unfold Negative
  infer_instance

theorem total_score (h : OK a) (u : List (Fin a.2.1 × Bool)) :
    (total a (u.map erase) : ZMod (modulus a)) =
      (score (target a) (FreeGroup.mk u)).toAdd := by
  induction u with
  | nil => simp [total, score, FreeGroup.lift_mk]
  | cons p u ih =>
    obtain ⟨e,b⟩ := p
    rw [List.map_cons]
    change ((amount a (erase (e,b)) + total a (u.map erase) : ℕ) : ZMod (modulus a)) = _
    rw [Nat.cast_add, ih]
    cases b <;> simp [amount, erase, Nat.cast_sub (label_lt a h e).le,
      score, FreeGroup.lift_mk, target]

theorem negative_iff (h : OK a) (u : List (Fin a.2.1 × Bool)) :
    Negative a (u.map erase) ↔
      exactWord (table a h) (FreeGroup.mk u) ∧ score (target a) (FreeGroup.mk u) ≠ 1 := by
  have hv : ∀ x ∈ u.map erase, x.1 < a.2.1 := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact z.1.isLt
  have hs : total a (u.map erase) % modulus a ≠ 0 ↔
      score (target a) (FreeGroup.mk u) ≠ 1 := by
    rw [← Multiplicative.toAdd.injective.ne_iff, ← total_score a h, toAdd_one,
      ne_eq, ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  rw [Negative, hs, and_iff_right hv, and_comm]
  exact and_congr_left' ⟨fun p i => (Wire.projected (base a) h.2.1 _ i).mp (p i i.isLt),
    fun p i hi => (Wire.projected (base a) h.2.1 _ ⟨i,hi⟩).mpr (p _)⟩

theorem negative_exists (h : OK a) :
    (∃ l, Negative a l) ↔ ¬Valid (table a h) (target a) := by
  constructor
  · rintro ⟨l,hl⟩ hv
    obtain ⟨u,rfl⟩ := Wire.lift_list l hl.1
    obtain ⟨he,hs⟩ := (negative_iff a h u).mp hl
    exact hs (hv _ he)
  · intro hn
    by_contra he
    apply hn
    rintro ⟨u⟩ hw
    by_contra hs
    exact he ⟨_,(negative_iff a h u).mpr ⟨hw,hs⟩⟩

namespace PR
open Primrec
variable {A : Type} [Primcodable A]

theorem amountP : Primrec₂ amount := by
  unfold Primrec₂ amount
  have he := labelP.comp (fst (α := Raw) (β := ℕ × Bool)) (fst.comp snd)
  exact Primrec.ite (Primrec.eq.comp (snd.comp snd) (const true)) he
    (nat_sub.comp (modulusP.comp fst) he)

theorem totalP : Primrec₂ total := by
  have hh : Primrec₂ (fun (a : Raw × Word) (z : (ℕ × Bool) × ℕ) => amount a.1 z.1 + z.2) :=
    (nat_add.comp (amountP.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  have hp := list_foldr (snd (α := Raw) (β := Word)) (const 0) hh
  exact hp

theorem negativeP : PrimrecRel Negative := by
  change PrimrecPred (fun z : Raw × Word => Negative z.1 z.2)
  unfold Negative
  apply PrimrecPred.and
  · apply Wire.PR.allIn snd
    exact nat_lt.comp (fst.comp snd) (fst.comp (snd.comp (fst.comp fst)))
  · apply PrimrecPred.and
    · exact (Primrec.eq.comp (nat_mod.comp (totalP.comp fst snd) (modulusP.comp fst))
        (const 0)).not
    · apply Wire.PR.bounded (fst.comp fst)
      exact Primrec.eq.comp (Wire.PR.reduceP.comp
        (Wire.PR.readP (baseP.comp (fst.comp fst)) (snd.comp fst) snd)) (const [])

end PR

#print axioms negative_iff
#print axioms PR.negativeP
end XG.Cyclic.Code
