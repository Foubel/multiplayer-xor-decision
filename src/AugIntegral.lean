import AugDim

/-!
Calcul entier des deux gradués sur les quotients d'un groupe libre de
rang arbitraire. Dans ce fichier les seules données sont le groupe libre
et les indices naturels. Les hypothèses de liberté des tronqués utilisées
dans l'argument de (N1) sont ici des conclusions de la récurrence.
-/

namespace XG.Aug
noncomputable section
open scoped TensorProduct

variable {G H : Type} [Group G] [Group H]

theorem dimZero_one (x : Dim G 0) : x = 1 := by
  obtain ⟨g, rfl⟩ := dimProj_surj G 0 x
  exact (dimProj_one _ _).mpr (diff_mem_fil g)

theorem dimZero_fil (G : Type) [Group G] {m : ℕ} (hm : 0 < m) :
    fil (Dim G 0) m = ⊥ := by
  apply bot_unique
  refine (fil_anti (G := Dim G 0) (m := 1) hm).trans ?_
  rw [fil_one, aug, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  rw [dimZero_one x, diff_one]
  exact Submodule.zero_mem _

theorem freeLayer (G : Type) [Group G] [IsFreeGroup G] (c : ℕ) :
    Module.Free ℤ (Additive (Layer G c)) := by
  have t := freeTr_free G ((c+1)+1)
  have f := Module.Free.of_equiv (dimTrEquiv G (c+1))
  exact (layer_depth G c).free

/-- Absence de torsion renforcée en liberté, à tout ordre. -/
theorem freeTr_dim (G : Type) [Group G] [IsFreeGroup G] (c m : ℕ) :
    Module.Free ℤ (Tr (Dim G c) m) := by
  induction c generalizing m with
  | zero =>
    cases m with
    | zero => exact free_top _
    | succ m =>
      exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ (dimZero_fil G (Nat.succ_pos m))).symm
  | succ c ih =>
    have l := freeLayer G c
    exact freeTr_step (layer_exact G c) (layer_depth G c) (Nat.succ_pos c) (fun r _ => ih r) m

theorem torsionFree_dim (G : Type) [Group G] [IsFreeGroup G] (c m : ℕ) :
    Module.IsTorsionFree ℤ (Tr (Dim G c) m) := by
  have := freeTr_dim G c m
  infer_instance

/-- Version sur les représentants, sans type de quotient. -/
theorem saturated_dim (G : Type) [Group G] [IsFreeGroup G] (c m : ℕ)
    (n : ℤ) (hn : n ≠ 0) (x : ZR (Dim G c)) (hx : n • x ∈ fil (Dim G c) m) :
    x ∈ fil (Dim G c) m := by
  have := torsionFree_dim G c m
  have h : (fil (Dim G c) m).mkQ (n • x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [map_smul, smul_eq_zero] at h
  exact (Submodule.Quotient.mk_eq_zero _).mp (h.resolve_left hn)

attribute [local instance] freeLayer freeTr_dim

def dimN1 (G : Type) [Group G] [IsFreeGroup G] (c a : ℕ) :
    T (Layer G c) a ⊗[ℤ] ZR (Dim G c) ≃ₗ[ℤ] First (inc G c) a :=
  n1 (layer_exact G c) (layer_depth G c) a

def dimN1tr (G : Type) [Group G] [IsFreeGroup G] (c a : ℕ) {r : ℕ} (hr : 0 < r) :
    T (Layer G c) a ⊗[ℤ] Tr (Dim G c) r ≃ₗ[ℤ] FirstTr (inc G c) a ((c+1)*a+r) :=
  n1tr (layer_exact G c) (layer_depth G c) a hr

def dimN2 (G : Type) [Group G] [IsFreeGroup G] (c a : ℕ) {r : ℕ} (hr : 0 < r) :
    T (Layer G c) a ⊗[ℤ] fil (Dim G c) r ≃ₗ[ℤ] Second (inc G c) a ((c+1)*a+r) :=
  n2 (layer_exact G c) (layer_depth G c) a hr

variable [IsFreeGroup G] [IsFreeGroup H]

theorem dimN1_natural (f : G →* H) (c a : ℕ) (w : T (Layer G c) a ⊗[ℤ] ZR (Dim G c)) :
    (layer_square f c).first a (dimN1 G c a w) =
      dimN1 H c a (TensorProduct.map (tMap (layerMap f c) a) (rmap (dimMap f c)).toLinearMap w) :=
  n1_natural _ _ _ _ (layer_square f c) a w

theorem dimN1tr_natural (f : G →* H) (c a : ℕ) {r : ℕ} (hr : 0 < r)
    (w : T (Layer G c) a ⊗[ℤ] Tr (Dim G c) r) :
    (layer_square f c).firstTr a ((c+1)*a+r) (dimN1tr G c a hr w) =
      dimN1tr H c a hr (TensorProduct.map (tMap (layerMap f c) a) (trMap (dimMap f c) r) w) :=
  n1tr_natural _ _ _ _ (layer_square f c) a hr w

theorem dimN2_natural (f : G →* H) (c a : ℕ) {r : ℕ} (hr : 0 < r)
    (w : T (Layer G c) a ⊗[ℤ] fil (Dim G c) r) :
    (layer_square f c).second a ((c+1)*a+r) (dimN2 G c a hr w) =
      dimN2 H c a hr (TensorProduct.map (tMap (layerMap f c) a) (linFil (dimMap f c) r) w) :=
  n2_natural _ _ _ _ (layer_square f c) a hr w

end
end XG.Aug
