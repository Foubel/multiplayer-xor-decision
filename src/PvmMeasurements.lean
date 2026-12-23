import Goals
import Mathlib.Tactic.Abel

/-! Audit formel indépendant du codage des mesures. Les deux projections
orthogonales d'une question binaire donnent une involution unitaire, et
réciproquement, sur le même espace et le même vecteur. -/
namespace XG.Binary
noncomputable section

/-- Modèle projectif binaire à projections bornées. Les orthogonalités des
images et la somme égale à l'identité impliquent l'auto-adjonction. -/
@[ext] structure PVM (k n : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  ξ : V
  unit : ‖ξ‖ = 1
  P : Fin k → Fin n → Bool → V →L[ℂ] V
  total : ∀ i x u, P i x false u + P i x true u = u
  idem : ∀ i x b u, P i x b (P i x b u) = P i x b u
  orth : ∀ i x u v, inner ℂ (P i x false u) (P i x true v) = 0
  cross : ∀ i j, i ≠ j → ∀ x y b c u, P i x b (P j y c u) = P j y c (P i x b u)

variable {k m n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

namespace PVM
variable (M : PVM k n V)

theorem adjoint (i : Fin k) (x : Fin n) (b : Bool) (u v : V) :
    inner ℂ (M.P i x b u) v = inner ℂ u (M.P i x b v) := by
  have h : inner ℂ (M.P i x true u) (M.P i x false v) = 0 :=
    inner_eq_zero_symm.mp (M.orth i x v u)
  calc
    _ = inner ℂ (M.P i x b u) (M.P i x false v + M.P i x true v) := by rw [M.total]
    _ = inner ℂ (M.P i x false u + M.P i x true u) (M.P i x b v) := by
      cases b <;> rw [inner_add_right, inner_add_left, M.orth, h]
    _ = _ := by rw [M.total]

theorem opposite (i : Fin k) (x : Fin n) (b : Bool) (u : V) :
    M.P i x b (M.P i x (!b) u) = 0 := by
  cases b
  · have h := M.total i x (M.P i x true u)
    rw [M.idem] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  · have h := M.total i x (M.P i x false u)
    rw [M.idem] at h
    exact add_left_cancel (h.trans (add_zero _).symm)

theorem pythagoras (i : Fin k) (x : Fin n) (u : V) :
    ‖u‖^2 = ‖M.P i x false u‖^2 + ‖M.P i x true u‖^2 := by
  have e := norm_add_sq (𝕜 := ℂ) (M.P i x false u) (M.P i x true u)
  rw [M.total, M.orth] at e
  simpa using e

def signed (i : Fin k) (x : Fin n) : V →ₗ[ℂ] V :=
  (M.P i x false).toLinearMap - (M.P i x true).toLinearMap

theorem signed_apply (i : Fin k) (x : Fin n) (u : V) :
    M.signed i x u = M.P i x false u - M.P i x true u := rfl

theorem signed_involutive (i : Fin k) (x : Fin n) : Function.Involutive (M.signed i x) := by
  intro u
  have e₀ : M.P i x false (M.P i x true u) = 0 := M.opposite _ _ false _
  have e₁ : M.P i x true (M.P i x false u) = 0 := M.opposite _ _ true _
  rw [signed_apply,signed_apply,map_sub,map_sub,M.idem,M.idem,e₀,e₁,
      sub_zero,zero_sub,sub_neg_eq_add,M.total]

theorem signed_isometry (i : Fin k) (x : Fin n) (u : V) :
    ‖M.signed i x u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [signed_apply,norm_sub_sq (𝕜 := ℂ),M.orth,M.pythagoras i x u]
  simp

def U (i : Fin k) (x : Fin n) : V ≃ₗᵢ[ℂ] V :=
  ⟨⟨M.signed i x,M.signed i x,M.signed_involutive i x,M.signed_involutive i x⟩,
    M.signed_isometry i x⟩

theorem U_apply (i : Fin k) (x : Fin n) (u : V) :
    M.U i x u = M.P i x false u - M.P i x true u := rfl

theorem PU {i j : Fin k} (h : i ≠ j) (x y : Fin n) (b : Bool) (u : V) :
    M.P i x b (M.U j y u) = M.U j y (M.P i x b u) := by
  rw [U_apply,U_apply,map_sub,M.cross _ _ h,M.cross _ _ h]

def toPlay : Play k n V where
  v := M.ξ
  unit := M.unit
  U := M.U
  square i x := LinearIsometryEquiv.ext (M.signed_involutive i x)
  cross := by
    intro i j h x y
    apply LinearIsometryEquiv.ext
    intro u
    change M.U i x (M.U j y u) = M.U j y (M.U i x u)
    rw [M.U_apply i,M.U_apply i,map_sub,M.PU h,M.PU h]

end PVM

namespace Observable
variable (U : V ≃ₗᵢ[ℂ] V)

/-- Projections spectrales de l'involution, avec false pour la valeur +1. -/
def cut : Bool → V →L[ℂ] V
  | false => (2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ V + U.toContinuousLinearEquiv.toContinuousLinearMap)
  | true => (2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ V - U.toContinuousLinearEquiv.toContinuousLinearMap)

theorem cut₀ (u : V) : cut U false u = (2 : ℂ)⁻¹ • (u + U u) := rfl
theorem cut₁ (u : V) : cut U true u = (2 : ℂ)⁻¹ • (u - U u) := rfl

theorem half (u : V) : (2 : ℂ)⁻¹ • (u + u) = u := by
  rw [← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem total (u : V) : cut U false u + cut U true u = u := by
  rw [cut₀,cut₁,← smul_add,add_add_sub_cancel,half]

theorem recover (u : V) : cut U false u - cut U true u = U u := by
  rw [cut₀,cut₁,← smul_sub,show u + U u - (u - U u) = U u + U u by abel,half]

variable {U}

theorem eig₀ (h : U * U = 1) (u : V) : U (cut U false u) = cut U false u := by
  have inv : U (U u) = u := LinearIsometryEquiv.ext_iff.mp h u
  rw [cut₀,map_smul,map_add,inv,add_comm]

theorem eig₁ (h : U * U = 1) (u : V) : U (cut U true u) = -cut U true u := by
  have inv : U (U u) = u := LinearIsometryEquiv.ext_iff.mp h u
  rw [cut₁,map_smul,map_sub,inv,← neg_sub u (U u),smul_neg]

theorem idem (h : U * U = 1) (b : Bool) (u : V) : cut U b (cut U b u) = cut U b u := by
  cases b
  · rw [cut₀ U (cut U false u),eig₀ h,half]
  · rw [cut₁ U (cut U true u),eig₁ h,sub_neg_eq_add,half]

theorem orth (h : U * U = 1) (u v : V) :
    inner ℂ (cut U false u) (cut U true v) = 0 := by
  have e := U.inner_map_map (cut U false u) (cut U true v)
  rw [eig₀ h,eig₁ h,inner_neg_right] at e
  exact neg_eq_self.mp e

theorem commute_cut {T : V ≃ₗᵢ[ℂ] V} (h : Commute U T) (b : Bool) (u : V) :
    U (cut T b u) = cut T b (U u) := by
  have e : U (T u) = T (U u) := LinearIsometryEquiv.ext_iff.mp h.eq u
  cases b
  · rw [cut₀,cut₀,map_smul,map_add,e]
  · rw [cut₁,cut₁,map_smul,map_sub,e]

theorem cross {T : V ≃ₗᵢ[ℂ] V} (h : Commute U T) (b c : Bool) (u : V) :
    cut U b (cut T c u) = cut T c (cut U b u) := by
  cases b
  · rw [cut₀,cut₀,map_smul,map_add,commute_cut h]
  · rw [cut₁,cut₁,map_smul,map_sub,commute_cut h]

end Observable

def ofPlay (M : Play k n V) : PVM k n V where
  ξ := M.v
  unit := M.unit
  P i x := Observable.cut (M.U i x)
  total _ _ := Observable.total _
  idem i x := Observable.idem (M.square i x)
  orth i x := Observable.orth (M.square i x)
  cross i j h x y := Observable.cross (M.cross i j h x y)

theorem toPlay_ofPlay (M : Play k n V) : (ofPlay M).toPlay = M := by
  have e : (ofPlay M).U = M.U := by
    funext i x
    exact LinearIsometryEquiv.ext (Observable.recover _)
  cases M
  unfold PVM.toPlay
  simp only [e]
  rfl

theorem ofPlay_toPlay (M : PVM k n V) : ofPlay M.toPlay = M := by
  have e : (fun i x => Observable.cut (M.U i x)) = M.P := by
    funext i x b
    apply ContinuousLinearMap.ext
    intro u
    cases b
    · have h : u + M.U i x u = M.P i x false u + M.P i x false u := by
        rw [M.U_apply]
        calc
          _ = (M.P i x false u + M.P i x true u) +
              (M.P i x false u - M.P i x true u) := by rw [M.total]
          _ = _ := add_add_sub_cancel _ _ _
      rw [Observable.cut₀,h,Observable.half]
    · have h : u - M.U i x u = M.P i x true u + M.P i x true u := by
        rw [M.U_apply]
        calc
          _ = (M.P i x false u + M.P i x true u) -
              (M.P i x false u - M.P i x true u) := by rw [M.total]
          _ = _ := by abel
      rw [Observable.cut₁,h,Observable.half]
  exact PVM.ext rfl e

/-- Équivalence sur le même espace. La complétude sera requise au supremum. -/
def equiv : PVM k n V ≃ Play k n V where
  toFun := PVM.toPlay
  invFun := ofPlay
  left_inv := ofPlay_toPlay
  right_inv := toPlay_ofPlay

#print axioms XG.Binary.equiv

end
end XG.Binary
