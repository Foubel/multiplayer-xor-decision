import SizeCap
import SizeCong
import SizeTensor
import MainResults

/-! A primitive recursive local dimension cap depending only on the
number of players and clauses. The finite detector uses one and the
same quotient in every coordinate, after shrinking the alphabet. -/
namespace XG.Size
open RatPoly
variable {k m n : ℕ}

theorem witness_m (q : Table k m m) (t : Targets m) (hv : Valid q t) :
    ∃ d ≤ dim k m, Witness q t d := by
  let s := degree k
  let b := 2 ^ budget k m s
  have hb : 0 < b := Nat.two_pow_pos _
  let H := FinDet.cong (FreeGroup (Fin m)) (s+1) b
  let f := QuotientGroup.mk' H
  let : Finite (FreeGroup (Fin m) ⧸ H) := FinDet.finite_cong _ _ hb
  have hf : ∀ w, (∀ i, f (FreeGroup.map (q i) w) = 1) → score t w = 1 := by
    intro w hw
    exact detects_at q t ((valid_mod q t).mp hv) w (fun i =>
      (QuotientGroup.eq_one_iff (N := H) _).mp (hw i))
  rw [dim_eq]
  exact ⟨_,Nat.mul_le_mul_left 2 (card_cong m s b hb),detector_witness q t f hf⟩

theorem bounded_witness (q : Table k m n) (t : Targets m) :
    Valid q t ↔ ∃ d ≤ dim k m, Witness q t d := by
  constructor
  · intro hv
    obtain ⟨q',hv',back⟩ := shrink q t hv
    obtain ⟨d,hb,h⟩ := witness_m q' t hv'
    exact ⟨d,hb,back _ h⟩
  · rintro ⟨_,_,h⟩
    exact AugReview.witness_valid _ _ h

def Bounded (q : Table k m n) (t : Targets m) : Prop :=
  ∃ d ≤ dim k m, 0 < d ∧ ∃ M : Binary.Factor.Strategy k n (fun _ => d),
    ∀ j, M.clause q t j = 1

theorem bounded_perfect (q : Table k m n) (t : Targets m) :
    Bounded q t ↔ Binary.Factor.Perfect q t := by
  constructor
  · rintro ⟨d,_,hd,M,hM⟩
    exact ⟨fun _ => d,fun _ => hd,M,hM⟩
  · intro h
    have hv : Valid q t := by
      by_cases hm : m = 0
      · subst m
        intro w _
        have : score t = 1 := FreeGroup.ext_hom _ _ (fun j => Fin.elim0 j)
        rw [this]
        rfl
      have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hl : Law (fun _ : Fin m => (m : ℝ)⁻¹) :=
        ⟨fun _ => inv_pos.mpr hm', by simp [hm'.ne']⟩
      obtain ⟨_,_,_,_,_,_,fin⟩ := main_results.{0}
      exact (decision_spec q t).mp ((decision_lattice q t).mpr ((fin q t _ hl).2.2.2.mp h))
    obtain ⟨d,hb,hw⟩ := (bounded_witness q t).mp hv
    exact ⟨d,hb,witness_factors _ _ hw⟩

universe u

theorem bounded_factors (q : Table k m n) (t : Targets m) (p : Fin m → ℝ) (hp : Law p) :
    Binary.Large.Effect.commutingValue.{u} q t p = 1 ↔
      ∃ d ≤ dim k m, 0 < d ∧ ∃ M : Binary.Factor.Strategy k n (fun _ => d),
        ∀ j, M.clause q t j = 1 := by
  obtain ⟨_,_,_,_,_,_,fin⟩ := main_results.{u}
  obtain ⟨_,b,c,_⟩ := fin q t p hp
  exact (b.trans c).trans (bounded_perfect q t).symm

#print axioms bounded_witness
#print axioms bounded_factors
end XG.Size
