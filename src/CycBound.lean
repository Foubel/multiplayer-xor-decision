import CycDetect
import CycTensor
import CycDecision

/-! The dimension cap applies uniformly in the modulus, including composite
moduli. The codomain of a Mark records a zero amplitude separately. -/
namespace XG.Cyclic

theorem primrec_dim : Primrec (fun a : ℕ × ℕ × ℕ => dim a.1 a.2.1 a.2.2) :=
  Size.pow_rec.comp (Primrec.snd.comp .snd) (Size.primrec_sizeBits.comp .fst (Primrec.fst.comp .snd))

variable {k m n r : ℕ} [NeZero r]

theorem bounded_witness (q : Table k m n) (t : Targets m r) :
    Valid q t ↔ ∃ d ≤ dim k m r, Witness q t d := by
  constructor
  · intro hv
    obtain ⟨q',hv',back⟩ := shrink q t hv
    obtain ⟨G, _, _, f, hdim, hf⟩ := bounded_detector q' t hv'
    exact ⟨_,hdim,back _ (detector_witness q' t f hf)⟩
  · rintro ⟨_,_,h⟩
    exact witness_valid _ _ h

theorem decision_tensor (q : Table k m n) (t : Targets m r) (h : decision q t = true) :
    ∃ d ≤ dim k m r, AtDim q t d := by
  obtain ⟨d,hb,h'⟩ := (bounded_witness q t).mp ((decision_spec _ _).mp h)
  exact ⟨d,hb,witness_tensor _ _ h'⟩

#print axioms primrec_dim
#print axioms bounded_witness
#print axioms decision_tensor
end XG.Cyclic
