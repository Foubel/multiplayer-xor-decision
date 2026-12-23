import LiftRunFox

/-! A length cutoff for the depth test. We take Fox coefficients of
the inverse word so that adjoining a letter on the left gives a
one-step update for the first index. For alternating indices, the
positive and negative cases differ only by a sign. -/
namespace XG.LiftRun.Fox
open Aug
open Wire (Word)
noncomputable section

def coef : List ℕ → ZR F →ₗ[ℤ] ℤ
  | [] => eps F
  | i :: I => (coef I).comp ((Finsupp.lapply i).comp (fox basis))

theorem coef_cons (i : ℕ) (I : List ℕ) (z : ZR F) :
    coef (i::I) z = coef I (fox basis z i) := rfl

theorem coef_zero (I : List ℕ) {z : ZR F} (h : z ∈ fil F (I.length+1)) :
    coef I z = 0 := by
  induction I generalizing z with
  | nil => exact eps_zero h
  | cons i I ih => exact ih (fox_fil basis h i)

def atWord (I : List ℕ) (w : Word) : ℤ := coef I (atom (FreeGroup.mk w)⁻¹)

theorem atWord_zero {w : Word} {i : ℕ} {I : List ℕ}
    (h : FreeGroup.mk w ∈ delta F ((i::I).length+1)) : atWord (i::I) w = 0 := by
  have hc := coef_zero (i::I) (mem_delta.mp (Subgroup.inv_mem _ h))
  rwa [coef_cons,fox_diff,← fox_atom,← coef_cons] at hc

theorem atWord_empty (w : Word) : atWord [] w = 1 := eps_atom _

theorem atWord_one (i : ℕ) (I : List ℕ) : atWord (i::I) [] = 0 := by
  rw [atWord,coef_cons,← FreeGroup.one_eq_mk,inv_one,atom_one,fox_one,Finsupp.zero_apply,map_zero]

theorem update (u : Letter) (w : Word) (i : ℕ) (I : List ℕ) :
    atWord (i::I) (u::w) = atWord (i::I) w +
      if u.1 = i then if u.2 then -atWord I (u::w) else atWord I w else 0 := by
  obtain ⟨j,b⟩ := u
  unfold atWord
  rw [coef_cons,coef_cons]
  cases b
  · have hm : FreeGroup.mk ((j,false)::w) = (basis j)⁻¹ * FreeGroup.mk w := rfl
    rw [hm,mul_inv_rev,inv_inv,fox_atom,fox_atom,track_mul,track_gen,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply,map_add]
    by_cases h : j = i <;> simp [h]
  · have hm : FreeGroup.mk ((j,true)::w) = basis j * FreeGroup.mk w := rfl
    rw [hm,mul_inv_rev,fox_atom,fox_atom,track_mul,track_inv basis (basis j),track_gen,
      Finsupp.add_apply,Finsupp.smul_apply,Finsupp.neg_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul,Finsupp.single_apply,map_add,atom_mul]
    by_cases h : j = i <;> simp [h]

abbrev Alternating (I : List ℕ) := I.IsChain (· ≠ ·)

def sign (u : Letter) : ℤ := if u.2 then -1 else 1

theorem sign_ne (u : Letter) : sign u ≠ 0 := by unfold sign; split <;> decide

theorem unchanged (u : Letter) (w : Word) {I : List ℕ}
    (h : Alternating (u.1::I)) : atWord I (u::w) = atWord I w := by
  cases I with
  | nil => rw [atWord_empty,atWord_empty]
  | cons j I => rw [update,ite_eq_right (List.isChain_cons_cons.mp h).1,add_zero]

theorem advance (u : Letter) (w : Word) {i : ℕ} {I : List ℕ}
    (h : Alternating (i::I)) :
    atWord (i::I) (u::w) = atWord (i::I) w +
      if u.1 = i then sign u * atWord I w else 0 := by
  rw [update]
  by_cases e : u.1 = i
  · subst i
    rw [unchanged u w h]
    unfold sign
    split_ifs <;> simp
  · simp [e]

end
end XG.LiftRun.Fox
