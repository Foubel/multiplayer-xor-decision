import TapePlain
import StreamBinary
import StreamCyclic

/-! A single finite, one-tape machine for all player counts. It reads
the actual bit stream of the RAM preceded by k ones and a zero.
No number-theoretic coding of the table is needed as input. -/
namespace XG.Stream
open Bits.Wire Turing

def xorBits := dispatch Binary.run
def modBits := dispatch Residues.run

theorem dispatch_spec (f : ℕ → List Bool → Bool) (hem : ∀ k, f k [] = false) (l : List Bool) :
    dispatch f l = true ↔ ∃ k x, l = preface k x ∧ f k x = true := by
  constructor
  · intro h
    have hc : count l < l.length := by
      by_contra! hh
      rw [dispatch,List.drop_eq_nil_of_le (by omega),hem] at h
      contradiction
    obtain ⟨x,hx⟩ := RatPoly.Parse.has_header l hc
    exact ⟨count l,x,hx,by rw [← dispatch_preface f (count l) x,show preface (count l) x = l from hx.symm]; exact h⟩
  · rintro ⟨k,x,rfl,h⟩
    rwa [dispatch_preface]

theorem xor_primrec : Primrec xorBits := dispatchP Binary.runP
theorem mod_primrec : Primrec modBits := dispatchP Residues.runP

theorem xor_spec (l : List Bool) :
    xorBits l = true ↔ ∃ k, ∃ y : RatPoly.Parse.Game k,
      l = preface k y.wire ∧ XG.Binary.Factor.Perfect y.q y.t := by
  rw [xorBits,dispatch_spec _ (fun k => by rw [Binary.run,ite_eq_right]; exact fun h => (Nat.lt_irrefl 0 h.1))]
  simp only [Binary.run_eq,(RatPoly.Compile.binary _ _).1,RatPoly.Compile.Language]
  constructor
  · rintro ⟨k,x,hl,y,rfl,h⟩
    exact ⟨k,y,hl,h⟩
  · rintro ⟨k,y,rfl,h⟩
    exact ⟨k,y.wire,rfl,y,rfl,h⟩

theorem mod_spec (l : List Bool) :
    modBits l = true ↔ ∃ k, ∃ y : Cyclic.Parse.Game k,
      l = preface k y.wire ∧ Cyclic.TensorPerfect y.q y.t := by
  rw [modBits,dispatch_spec _ (fun k => by rw [Residues.run,ite_eq_right]; exact fun h => (Nat.lt_irrefl 0 h.1.1))]
  simp only [Residues.run_eq,(Cyclic.Compile.binary _ _).1,Cyclic.Compile.Language]
  constructor
  · rintro ⟨k,x,hl,y,rfl,h⟩
    exact ⟨k,y,hl,h⟩
  · rintro ⟨k,y,rfl,h⟩
    exact ⟨k,y.wire,rfl,y,rfl,h⟩

theorem input_length (k : ℕ) (l : List Bool) :
    (XG.Tape.input (preface k l)).length = k+3+l.length := by
  simp only [Tape.input_length,preface,header,List.length_append,
    List.length_replicate,List.length_singleton]
  omega

open XG.Tape in
theorem binary_machine :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine Symbol Q),
      (∀ l, (TM0.eval M (input l)).map answer = Part.some (xorBits l)) ∧
      ∀ k l, (TM0.eval M (input (preface k l))).map answer =
        Part.some (RatPoly.Compile.execute k l) := by
  obtain ⟨Q,fi,ii,M,h⟩ := stream xor_primrec.to_comp
  refine ⟨Q,fi,ii,M,h,fun k l => ?_⟩
  rw [h,xorBits,dispatch_preface,Binary.run_eq]

open XG.Tape in
theorem cyclic_machine :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine Symbol Q),
      (∀ l, (TM0.eval M (input l)).map answer = Part.some (modBits l)) ∧
      ∀ k l, (TM0.eval M (input (preface k l))).map answer =
        Part.some (Cyclic.Compile.execute k l) := by
  obtain ⟨Q,fi,ii,M,h⟩ := stream mod_primrec.to_comp
  refine ⟨Q,fi,ii,M,h,fun k l => ?_⟩
  rw [h,modBits,dispatch_preface,Residues.run_eq]

#print axioms xor_spec
#print axioms mod_spec
#print axioms binary_machine
#print axioms cyclic_machine
end XG.Stream
