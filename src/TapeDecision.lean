import TapeSimulation

namespace XG.Tape
open Turing PartrecToTM2 StateTransition

theorem finite_alphabet : Finite Symbol := by infer_instance

def answer (out : ListBlank Symbol) : Bool :=
  match (out.nth 1).2 K'.main with
  | some .bit1 => true
  | _ => false

def bit (b : Bool) : ℕ := bif b then 1 else 0

theorem answer_word (b : Bool) : answer (ListBlank.mk (word (bit b))) = b := by
  cases b <;> rfl

theorem different : ListBlank.mk (word 0) ≠ ListBlank.mk (word 1) := by
  intro h
  have he : answer (ListBlank.mk (word (bit false))) =
      answer (ListBlank.mk (word (bit true))) := congrArg answer h
  rw [answer_word,answer_word] at he
  contradiction

theorem word_injective : Function.Injective (fun x => ListBlank.mk (word x)) := by
  intro x y he
  by_contra hn
  have hp : Primrec (fun n => if n = x then 1 else (0 : ℕ)) :=
    Primrec.ite (Primrec.eq.comp .id (.const x)) (.const _) (.const _)
  obtain ⟨Q,_,_,M,h⟩ := simulate hp.to_comp
  have e : TM0.eval M (word x) = TM0.eval M (word y) := by
    have hg : (TM0.init (Λ := Q) (word x)) = TM0.init (word y) := by
      unfold TM0.init Turing.Tape.mk₁ Turing.Tape.mk₂
      change ListBlank.mk (word x) = ListBlank.mk (word y) at he
      rw [he]
    rw [TM0.eval,TM0.eval,hg]
  simp only [h,ite_true,ite_eq_right (Ne.symm hn)] at e
  exact different (Part.mem_some_iff.mp (Part.eq_some_iff.mp e))

/-- This predicate specifies the whole tape at and to the right of
the head. It also specifies the observable bit separately. -/
def Decides (f : ℕ → Bool) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine Symbol Q),
    ∀ x : ℕ, TM0.eval M (word x) = Part.some (ListBlank.mk (word (bit (f x)))) ∧
      (TM0.eval M (word x)).map answer = Part.some (f x)

theorem decide {f : ℕ → Bool} (hf : Computable f) : Decides f := by
  obtain ⟨Q,fin,ini,M,h⟩ := simulate (hf.cond (.const 1) (.const 0))
  refine ⟨Q,fin,ini,M,fun x => ⟨h x,?_⟩⟩
  have hx : TM0.eval M (word x) = Part.some (ListBlank.mk (word (bit (f x)))) := h x
  rw [hx,Part.map_some,answer_word]

#print axioms word_injective
#print axioms decide
end XG.Tape
