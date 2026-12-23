import TapeBitGames
import CycGns

/-! From the input cells to a halting configuration and the algebraic game value.
These statements assert termination without bounding the transition count. -/
namespace XG.Tape.Audit
open Turing
open scoped ComplexOrder
universe u

/-- The complex expectation of the joint effect is already real and nonnegative.
The resulting probabilities sum to one. Only different players need commute. -/
theorem joint {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {k n r : ℕ} [NeZero r] (M : Cyclic.Algebraic.Model k n r A)
    (x : Fin k → Fin n) (a : Fin k → ZMod r) :
    M.φ ((List.finRange k).map fun i => M.P i (x i) (a i)).prod = (M.probability x a : ℂ) ∧
    0 ≤ M.probability x a ∧ ∑ b, M.probability x b = 1 := by
  let F (i : Fin k) := M.P i (x i) (a i)
  have hp (l : List (Fin k)) (hl : l.Nodup) : 0 ≤ (l.map F).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons]
      apply Commute.mul_nonneg (M.nonneg _ _ _) (ih hl.2)
      apply Commute.list_prod_right
      intro b hb
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
      exact M.cross i j (fun h => hl.1 (h.symm ▸ hj)) _ _ _ _
  have h := Complex.nonneg_iff.mp (M.φ.map_nonneg (hp _ (List.nodup_finRange k)))
  refine ⟨Complex.ext rfl h.2.symm,h.1,?_⟩
  rw [← M.toPOVM_probability]
  exact M.toPOVM.probability_total x

/-- A single finite machine reaches a halting configuration on every input.
The right half of the tape, starting at the head, contains the canonical output. -/
theorem halt {f : List Bool → Bool} (hf : Computable f) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine Symbol Q),
      ∀ l, ∃ d, TM0.Reaches M (TM0.init (input l)) d ∧ TM0.step M d = none ∧
        d.Tape.right₀ = ListBlank.mk (word (bit (f l))) ∧
        answer d.Tape.right₀ = f l := by
  obtain ⟨Q,fi,ii,M,h⟩ := decide (hf.comp read_primrec.to_comp)
  refine ⟨Q,fi,ii,M,fun l => ?_⟩
  have he := (h (write l)).1
  simp only [word_write, read_write] at he
  obtain ⟨d,hd,ho⟩ := (Part.mem_map_iff _).mp (Part.eq_some_iff.mp he)
  obtain ⟨hr,hs⟩ := StateTransition.mem_eval.mp hd
  exact ⟨d,hr,hs,ho, (congrArg answer ho).trans (answer_word _)⟩

/-- One finite machine handles all bit strings, including malformed ones.
On cyclic games it tests both the algebraic value and its attainment at one. -/
theorem cyclic_game :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine Symbol Q),
      (∀ l, ∃ d, TM0.Reaches M (TM0.init (input l)) d ∧ TM0.step M d = none ∧
        d.Tape.right₀ = ListBlank.mk (word (bit (Stream.modBits l))) ∧
        answer d.Tape.right₀ = Stream.modBits l) ∧
      ∀ k (g : Cyclic.Parse.Game k) (p : Fin g.m → ℝ), Law p →
        ∃ d, TM0.Reaches M (TM0.init (input (Stream.preface k g.wire))) d ∧
          TM0.step M d = none ∧
          (answer d.Tape.right₀ = true ↔ Cyclic.Algebraic.value.{u} g.q g.t p = 1) ∧
          (answer d.Tape.right₀ = true ↔ 1 ∈ Cyclic.Algebraic.outcomes.{u} g.q g.t p) ∧
          (answer d.Tape.right₀ = true ↔ Cyclic.Factor.Perfect g.q g.t) := by
  obtain ⟨Q,fi,ii,M,h⟩ := halt Stream.mod_primrec.to_comp
  refine ⟨Q,fi,ii,M,h,?_⟩
  intro k g p hp
  obtain ⟨d,hd,hs,_,ha⟩ := h (Stream.preface k g.wire)
  rw [Stream.modBits,Stream.dispatch_preface,Stream.Residues.run_eq] at ha
  have hv := (Cyclic.Algebraic.value_eq.{u,u} g.q g.t p).trans
    (Cyclic.POVM.value_eq.{u,u} g.q g.t p)
  obtain ⟨hf,_,ho⟩ := Cyclic.Algebraic.criterion.{u} g.q g.t p g.hr hp
  have he : answer d.Tape.right₀ = true ↔ Cyclic.Algebraic.value.{u} g.q g.t p = 1 := by
    rw [ha,hv]
    exact (Cyclic.Compile.on_table.{u} g p hp).1
  exact ⟨d,hd,hs,he,he.trans ho,he.trans hf⟩

/-- One finite machine handles all bit strings, including malformed ones.
In the binary game a positive answer means nonmembership of the sign element. -/
theorem binary_game :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine Symbol Q),
      (∀ l, ∃ d, TM0.Reaches M (TM0.init (input l)) d ∧ TM0.step M d = none ∧
        d.Tape.right₀ = ListBlank.mk (word (bit (Stream.xorBits l))) ∧
        answer d.Tape.right₀ = Stream.xorBits l) ∧
      ∀ k (g : RatPoly.Parse.Game k) (p : Fin g.m → ℝ), Law p →
        ∃ d, TM0.Reaches M (TM0.init (input (Stream.preface k g.wire))) d ∧
          TM0.step M d = none ∧
          (answer d.Tape.right₀ = true ↔ Cyclic.Algebraic.value.{u} g.q g.t p = 1) ∧
          (answer d.Tape.right₀ = true ↔ BWH.sigma k g.n ∉ BWH.H g.q g.t) := by
  obtain ⟨Q,fi,ii,M,h⟩ := halt Stream.xor_primrec.to_comp
  refine ⟨Q,fi,ii,M,h,?_⟩
  intro k g p hp
  obtain ⟨d,hd,hs,_,ha⟩ := h (Stream.preface k g.wire)
  rw [Stream.xorBits,Stream.dispatch_preface,Stream.Binary.run_eq] at ha
  have hv := (Cyclic.Algebraic.value_eq.{u,u} g.q g.t p).trans
    (Cyclic.Two.positive_value.{u,u} g.q g.t p)
  have he : answer d.Tape.right₀ = true ↔ Cyclic.Algebraic.value.{u} g.q g.t p = 1 := by
    rw [ha,hv,RatPoly.Compile.execute_eq]
    exact (RatPoly.Compile.on_table.{u} g p hp).1
  exact ⟨d,hd,hs,he,he.trans (Cyclic.Algebraic.sigma.{u} g.q p g.t hp)⟩

/-- The binary sentinel contributes exactly the term `2 ^ l.length`. -/
theorem write_size (l : List Bool) :
    write l = 2^l.length + Bits.Wire.decode l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [write_append,List.length_append,List.length_singleton,pow_succ,ih,next]
    unfold Bits.Wire.decode
    rw [List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,Bits.Wire.feed]
    omega

#print axioms joint
#print axioms halt
#print axioms cyclic_game
#print axioms binary_game
#print axioms write_size
end XG.Tape.Audit
