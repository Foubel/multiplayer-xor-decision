import CycBlockSelect
import CycBlockSwap

/-! A projective dilation of one finite measurement, preserving every
operator commuting with the square roots via the diagonal extension. -/
namespace XG.Cyclic
noncomputable section

namespace Block

variable {I : Type} [Fintype I] [DecidableEq I] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem conjugate {U : V →L[ℂ] V} (hs : Sym U) (hu : U * U = 1)
    {P : I → V →L[ℂ] V} (hp : Projections P) :
    Projections (fun a => U * P a * U) where
  adj a x y := by
    simp only [mul_apply_eq_comp]
    rw [hs,hp.adj,hs]
  pair a b := by
    rw [← mul_assoc,← mul_assoc,mul_assoc (U * P a) U U,hu,mul_one,
      mul_assoc U (P a) (P b),hp.pair]
    split <;> simp
  unit := by
    rw [← Finset.sum_mul,← Finset.mul_sum,hp.unit,mul_one,hu]

variable [Zero I] (S : I → V →L[ℂ] V)

def Q (a : I) := swap S * select a * swap S

theorem Q_pvm (hs : ∀ a, Sym (S a)) (hu : (∑ a, S a * S a) = 1) :
    Projections (Q S) :=
  conjugate (swap_sym S hs) (swap_sq S hu) select_pvm

theorem Q_cross (A : V →L[ℂ] V) (h : ∀ a, Commute (S a) A) (a : I) :
    Commute (Q S a) (diag I A) :=
  ((swap_commute S A h).mul_left (select_commute a A)).mul_left (swap_commute S A h)

theorem Q_comp (hs : ∀ a, Sym (S a)) (a : I) (x y : V) :
    inner ℂ (embed I x) (Q S a (embed I y)) = inner ℂ x (S a (S a y)) := by
  simp only [Q,mul_apply_eq_comp]
  rw [← swap_sym S hs,PiLp.inner_apply,Fintype.sum_option,swap_embed_none,inner_zero_left,zero_add]
  rw [Finset.sum_eq_single a]
  · simp only [select_apply,Option.getD_some,ite_true,swap_embed_some]
    exact hs a x (S a y)
  · intro b _ hba
    simp [hba]
  · simp

variable {r : ℕ} [NeZero r]

def dilation (S : ZMod r → V →L[ℂ] V) (hs : ∀ a, Sym (S a))
    (hu : (∑ a, S a * S a) = 1) : SingleDilation S (Space (ZMod r) V) where
  embed := embed (ZMod r)
  diag := diag (ZMod r)
  Q := Q S
  pvm := Q_pvm S hs hu
  adj := diag_sym
  pos := diag_good
  act := diag_embed
  comp := Q_comp S hs
  cross := Q_cross S

end Block

universe u

theorem block : BlockLemma.{u} := by
  intro V _ _ _ r _ S hs hu
  exact ⟨Block.Space (ZMod r) V,inferInstance,inferInstance,inferInstance,
    ⟨Block.dilation S hs hu⟩⟩

#print axioms block
end
end XG.Cyclic
