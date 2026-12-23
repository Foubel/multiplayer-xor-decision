import CostExpansion
import CostLift
import CostPos

/-! Pair the expanded polynomial with a vector in the kernel of the
matrix. Different players are expanded one after the other. The losses
are absorbed by using degree s separately in every coordinate. -/
namespace XG.RatPoly.Expansion
noncomputable section
open RightDiff
variable {k n m s : ℕ}

abbrev ProductGroup (k n : ℕ) := Fin k → FreeGroup (Fin n)

def restrict (S : Finset (Fin k)) (x : Fin k → List (Fin n)) :
    ProductGroup k n :=
  fun i => if i ∈ S then rpos (x i) else 1

def place (i : Fin k) : FreeGroup (Fin n) →* ProductGroup k n :=
  MonoidHom.mulSingle (fun _ => FreeGroup (Fin n)) i

theorem restrict_insert (S : Finset (Fin k)) (i : Fin k) (hi : i ∉ S)
    (x : Fin k → List (Fin n)) :
    restrict (insert i S) x = restrict S x * place i (rpos (x i)) := by
  funext j
  change _ = _ * Pi.mulSingle (M := fun _ : Fin k => FreeGroup (Fin n)) i (rpos (x i)) j
  by_cases e : j = i
  · subst j; simp [restrict,hi]
  · simp [restrict,e]

theorem kills_sum {J : Type} [Fintype J] [Fintype (Pattern n s)]
    (v : J → Fin k → List (Fin n)) (S : Finset (Fin k))
    (x : J → ℚ) (P : ProductGroup k n → ℚ) (hP : Van (s+1) P)
    (h : ∀ u : Fin k → Pattern n s,
      (∑ j, x j * ∏ i ∈ S, ((v j i).sublists'.count (u i).val : ℚ)) = 0) :
    (∑ j, x j * P (restrict S (v j))) = 0 := by
  induction S using Finset.induction_on generalizing x P with
  | empty =>
    have hsum : ∑ j, x j = 0 := by simpa using h (fun _ => ⟨[], Nat.zero_le _⟩)
    have hrest (j : J) : restrict ∅ (v j) = 1 := by funext i; simp [restrict]
    simp only [hrest, ← Finset.sum_mul, hsum, zero_mul]
  | @insert i S hi ih =>
    simp_rw [restrict_insert S i hi, expand (place i) _ _ P hP, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro r _
    simp_rw [← mul_assoc]
    refine ih _ _ (van_of_le (op_van _ _ hP) (Nat.sub_le _ _)) ?_
    intro u
    have hu := h (Function.update u i r)
    simp only [Finset.prod_insert hi, Function.update_self] at hu
    refine Eq.trans (Finset.sum_congr rfl ?_) hu
    intro j _
    rw [mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun a ha => by
      rw [Function.update_of_ne (show a ≠ i by rintro rfl; contradiction)]

theorem eval_full (q : Table k m n) (x : Ind k m s → ℤ) (hx : Fits q s x)
    (P : ProductGroup k n → ℚ) (hP : Van (s+1) P) :
    (∑ j, (x j : ℚ) * P (fun i =>
      FreeGroup.map (q i) (rpos ((cols k m s).get j)))) = 0 := by
  let _ := patternFT n s
  let v (j : Ind k m s) (i : Fin k) := ((cols k m s).get j).map (q i)
  have he (j : Ind k m s) :
      (fun i => FreeGroup.map (q i) (rpos ((cols k m s).get j))) =
        restrict Finset.univ (v j) := by
    funext a
    simp [restrict, v]
  simp_rw [he]
  refine kills_sum v _ _ _ hP ?_
  intro u
  have H := congrArg (Int.cast : ℤ → ℚ) (hx u)
  simpa only [feature, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Int.cast_zero]
    using H

end
end XG.RatPoly.Expansion

namespace XG.RatPoly
variable {k m n s : ℕ}

theorem test_of_truncated (q : Table k m n) (t : Targets m) (h : Truncated q t (s+1)) :
    Test q t s := by
  intro x hx
  obtain ⟨P,hP,hval⟩ := lift_sign q t s h
  have he := Expansion.eval_full q x ((gram_iff q s x).mp hx) P hP
  choose z hz ht using fun j => hval (rpos ((cols k m s).get j))
  simp_rw [hz] at he
  have hi : ∑ j, x j * z j = 0 := by exact_mod_cast he
  have hm := congrArg (Int.cast : ℤ → ZMod 2) hi
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, ht, score_rpos] at hm
  exact hm

end XG.RatPoly
