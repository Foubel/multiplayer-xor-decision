import PvmLargeCyclic
import PvmBorn

/-!
Le transport de la représentation cyclique est commun aux mesures
projectives et aux mesures positives. Les deux conditions sont isolées
et leur conservation est vérifiée séparément.
-/
namespace XG.Binary.Large
noncomputable section
universe u v

structure Model (k n : ℕ) (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  ξ : V
  unit : ‖ξ‖ = 1
  P : Fin k → Fin n → Bool → V →L[ℂ] V
  total : ∀ i x u, P i x false u + P i x true u = u
  cross : ∀ i j, i ≠ j → ∀ x y b c u, P i x b (P j y c u) = P j y c (P i x b u)

variable {k m n : ℕ}
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

namespace Model
variable (M : Model k n V)

structure Projective : Prop where
  idem : ∀ i x b u, M.P i x b (M.P i x b u) = M.P i x b u
  orth : ∀ i x u v, inner ℂ (M.P i x false u) (M.P i x true v) = 0

structure Positive : Prop where
  adj : ∀ i x b u v, inner ℂ (M.P i x b u) v = inner ℂ u (M.P i x b v)
  pos : ∀ i x b u, 0 ≤ (inner ℂ u (M.P i x b u)).re

def vec (x : Fin k → Fin n) (a : Fin k → Bool) : V :=
  ((List.finRange k).map (fun i => M.P i (x i) (a i))).prod M.ξ

def projectiveProb (x : Fin k → Fin n) (a : Fin k → Bool) : ℝ := ‖M.vec x a‖^2

def effectProb (x : Fin k → Fin n) (a : Fin k → Bool) : ℝ :=
  (inner ℂ M.ξ (M.vec x a)).re

def score (prob : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    (q : Table k m n) (t : Targets m) (p : Fin m → ℝ) : ℝ :=
  ∑ e, p e * ∑ a : Fin k → Bool, if parity a = t e then prob (fun i => q i e) a else 0

structure Restricts (N : Model k n W) (f : W →ₗᵢ[ℂ] V) : Prop where
  state : f N.ξ = M.ξ
  intertwine : ∀ i x b w, f (N.P i x b w) = M.P i x b (f w)

theorem resize [CompleteSpace V] :
    ∃ (W : Type v) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (_ : CompleteSpace W) (N : Model k n W) (f : W →ₗᵢ[ℂ] V), M.Restricts N f := by
  let T (a : Fin k × Fin n × Bool) := M.P a.1 a.2.1 a.2.2
  obtain ⟨W,g,I,c,f,⟨η,hη⟩,stable⟩ := Cyclic.model.{u,v} T M.ξ
  have H (i x b) := Cyclic.restrict f (M.P i x b) (stable (i,x,b))
  let A (i x b) := (H i x b).choose
  have ha (i x b w) : f (A i x b w) = M.P i x b (f w) := (H i x b).choose_spec w
  refine ⟨W,g,I,c,⟨η,?_,A,?_,?_⟩,f,hη,ha⟩
  · rw [← f.norm_map,hη,M.unit]
  · intro i x w
    apply f.injective
    rw [map_add,ha,ha,M.total]
  · intro i j h x y b r w
    apply f.injective
    rw [ha,ha,ha,ha,M.cross _ _ h]

namespace Restricts

variable {M} {N : Model k n W} {f : W →ₗᵢ[ℂ] V} (h : M.Restricts N f)
include h

theorem projective (hM : M.Projective) : N.Projective where
  idem i x b w := by
    apply f.injective
    rw [h.intertwine,h.intertwine,hM.idem]
  orth i x u v := by
    rw [← f.inner_map_map,h.intertwine,h.intertwine,hM.orth]

theorem positive (hM : M.Positive) : N.Positive where
  adj i x b u v := by
    rw [← f.inner_map_map,← f.inner_map_map u,h.intertwine,h.intertwine,hM.adj]
  pos i x b u := by
    rw [← f.inner_map_map,h.intertwine]
    exact hM.pos _ _ _ _

theorem map_list (l : List (Fin k)) (x : Fin k → Fin n) (a : Fin k → Bool) :
    f ((l.map (fun i => N.P i (x i) (a i))).prod N.ξ) =
    (l.map (fun i => M.P i (x i) (a i))).prod M.ξ := by
  induction l with
  | nil => exact h.state
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
      mul_apply_eq_comp,mul_apply_eq_comp,h.intertwine,ih]

theorem map_vec (x : Fin k → Fin n) (a : Fin k → Bool) :
    f (N.vec x a) = M.vec x a := h.map_list _ _ _

theorem projectiveProb : N.projectiveProb = M.projectiveProb := by
  funext x a
  unfold Model.projectiveProb
  rw [← f.norm_map,h.map_vec]

theorem effectProb : N.effectProb = M.effectProb := by
  funext x a
  unfold Model.effectProb
  rw [← f.inner_map_map,h.state,h.map_vec]

end Restricts
end Model

#print axioms XG.Binary.Large.Model.resize
#print axioms XG.Binary.Large.Model.Restricts.projectiveProb
#print axioms XG.Binary.Large.Model.Restricts.effectProb
end
end XG.Binary.Large
