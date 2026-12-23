import Words
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! Reading a word with all players at once factors through the product
of their free groups. Operators of a single player need not commute. -/
namespace XG

variable {E G A : Type} [Group G]

theorem commute_lifts (u v : E → G) (h : ∀ a b, Commute (u a) (v b))
    (x y : FreeGroup E) : Commute (FreeGroup.lift u x) (FreeGroup.lift v y) := by
  induction x using FreeGroup.induction_on with
  | one => rw [map_one]; exact Commute.one_left _
  | inv_of i ih => rw [map_inv]; exact ih.inv_left
  | mul x z hx hz => rw [map_mul]; exact hx.mul_left hz
  | of i =>
    rw [FreeGroup.lift_apply_of]
    induction y using FreeGroup.induction_on with
    | one => rw [map_one]; exact Commute.one_right _
    | inv_of j ih => rw [map_inv]; exact ih.inv_right
    | mul x z hx hz => rw [map_mul]; exact hx.mul_right hz
    | of j => rw [FreeGroup.lift_apply_of]; exact h i j

theorem lift_pair (u v : E → G) (h : ∀ a b, Commute (u a) (v b)) (w : FreeGroup E) :
    FreeGroup.lift (fun e => u e * v e) w = FreeGroup.lift u w * FreeGroup.lift v w := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simp
  | inv_of i ih =>
    rw [map_inv, ih, mul_inv_rev, map_inv, map_inv]
    exact (commute_lifts u v h _ _).inv_left.inv_right.symm.eq
  | mul x y hx hy =>
    rw [map_mul, hx, hy, map_mul, map_mul]
    exact (commute_lifts u v h y x).symm.mul_mul_mul_comm _ _

theorem eval_local (q : E → A) (u : A → G) (w : FreeGroup E) :
    FreeGroup.lift (fun e => u (q e)) w = FreeGroup.lift u (FreeGroup.map q w) := by
  have he : FreeGroup.lift (fun e => u (q e)) = (FreeGroup.lift u).comp (FreeGroup.map q) := by
    apply FreeGroup.ext_hom
    intro x
    simp
  exact DFunLike.congr_fun he w

variable {k m n : ℕ}

theorem exact_eval (q : Table k m n) (U : Fin k → Fin n → G)
    (hc : ∀ i j, i ≠ j → ∀ x y, Commute (U i x) (U j y))
    {w} (hw : exactWord q w) (l : List (Fin k)) (hl : l.Nodup) :
    FreeGroup.lift (fun e => (l.map (fun i => U i (q i e))).prod) w = 1 := by
  induction l with
  | nil =>
    have h : FreeGroup.lift (fun _ : Fin m => (1 : G)) = 1 := by
      apply FreeGroup.ext_hom
      intro
      simp
    simp only [List.map_nil,List.prod_nil,h,MonoidHom.one_apply]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons,List.prod_cons]
    rw [lift_pair, eval_local, hw, map_one, ih hl.2, one_mul]
    intro a b
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact hc i j (fun e => hl.1 (e.symm ▸ hj)) _ _

end XG
