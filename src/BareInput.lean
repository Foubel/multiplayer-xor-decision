import BareErase
import BareCode
import CostRAMPolynomial

/-! The address-only loader and the certified loader write identical
blocks in the same order, including for the empty bit string. -/
namespace Bits.Bare

private theorem load_items {w : ℕ} (H : RAM.Heap w) (l : List Bool)
    (h : ∀ x ∈ l.map Wire.bit, Small w x) :
    counters H.raw (l.map Bool.toNat) = many (RAM.loadList H (l.map Wire.bit) h) := by
  induction l generalizing H with
  | nil => rfl
  | cons b l ih =>
    let a := RAM.load H (Wire.bit b) (h _ (by simp))
    have ht : ∀ x ∈ l.map Wire.bit, Small w x := fun x hx => h _ (by simp [hx])
    rw [List.map_cons, counters]
    change (add H.raw (.num b.toNat)).thenR
      ((counters a.heap.raw (l.map Bool.toNat)).finish
        (H.next :: (counters a.heap.raw (l.map Bool.toNat)).out)) = _
    rw [ih a.heap ht]
    rfl

theorem load_eq (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w) :
    loadBits l = one (RAM.load (RAM.start w) (Wire.input l) (Wire.input_ok w l (by omega))) := by
  have h := Wire.input_ok w l (by omega)
  rw [Wire.input, encL, Small] at h
  unfold loadBits
  rw [show start = (RAM.start w).raw from rfl, load_items _ _ h]
  rfl

#print axioms load_eq

end Bits.Bare
