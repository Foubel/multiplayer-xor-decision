import WireComputation
import PvmMain

/-! A single machine-input problem, with no law or promise of termination
supplied as auxiliary information. The code for a game is a natural number
in Mathlib's standard encoding for products, lists, Booleans and naturals.
Undecodable words and malformed input arrays are rejected. -/
namespace XG.Wire

def decideRaw : Raw → Bool := solve decideXor

theorem computable_raw : Computable decideRaw := compute lifting.total

def decideCode (x : ℕ) : Bool :=
  Option.casesOn (Encodable.decode (α := Raw) x) false decideRaw

theorem computable_code : Computable decideCode := by
  exact Computable.option_casesOn (o := Encodable.decode (α := Raw))
    (g := fun (_ : ℕ) (r : Raw) => decideRaw r)
    Primrec.decode.to_comp (Computable.const false)
    (computable_raw.comp Computable.snd).to₂

variable {k m n : ℕ} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

def encodeGame : ℕ := Encodable.encode (pack q t)

theorem code_eq : decideCode (encodeGame q t) = decideXor q t := by
  rw [decideCode,encodeGame,Encodable.encodek]
  exact solve_pack q t decideXor

theorem raw_valid : decideRaw (pack q t) = true ↔ Valid q t := by
  unfold decideRaw
  rw [solve_pack]
  exact AugReview.run_iff_valid q t (lifting.total q t)

theorem uniform_decision :
    Computable decideCode ∧
    ∀ {k m n} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ), Law p →
      (decideCode (encodeGame q t) = true ↔ Binary.commutingValue q t p = 1) ∧
      (decideCode (encodeGame q t) = true ↔ Binary.TensorPerfect q t) := by
  refine ⟨computable_code,?_⟩
  intro k m n q t p hp
  rw [code_eq]
  exact Binary.decision q t p hp

#print axioms computable_raw
#print axioms uniform_decision

end XG.Wire
