import AugMonTest
import ChainFree

/-!
Le morphisme l ↦ [j l]−1 dans le tronqué d'ordre c+1 est additif
et injectif sous les deux conditions exprimées par `Depth`.
Sa source est libre si le tronqué l'est. Les tests de coefficients
s'étendent le long de ce morphisme, sans hypothèse de facteur direct.
-/

namespace XG.Aug
noncomputable section

variable {L Q ι : Type} [CommGroup L] [Group Q]

structure Depth (j : L →* Q) (c : ℕ) : Prop where
  weight : ∀ l, diff (j l) ∈ fil Q c
  separated : ∀ l, diff (j l) ∈ fil Q (c+1) → l = 1

namespace Depth
variable {j : L →* Q} {c : ℕ} (h : Depth j c)

def lead (h : Depth j c) : Additive L →ₗ[ℤ] Tr Q (c+1) :=
  linDiff ((fil Q (c+1)).mkQ.comp (rmap j).toLinearMap) (by
    intro l k
    change (fil Q (c+1)).mkQ (rmap j (diff l * diff k)) = 0
    rw [map_mul (rmap j), rmap_diff, rmap_diff]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (fil_mul (h.weight l) (diff_mem_fil _)))

@[simp] theorem lead_apply (x : Additive L) :
    h.lead x = (fil Q (c+1)).mkQ (diff (j x.toMul)) := by
  change (fil Q (c+1)).mkQ (rmap j (diff x.toMul)) = _
  rw [rmap_diff]

theorem lead_injective : Function.Injective h.lead := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  rw [lead_apply] at hx
  exact Additive.toMul.injective (h.separated x.toMul ((Submodule.Quotient.mk_eq_zero _).mp hx))

include h in
theorem free [Module.Free ℤ (Tr Q (c+1))] : Module.Free ℤ (Additive L) :=
  XG.free_of_injective h.lead h.lead_injective

theorem lead_shift (q : Q) (l : L) :
    (fil Q (c+1)).mkQ (atom (q * j l)) =
      (fil Q (c+1)).mkQ (atom q) + h.lead (Additive.ofMul l) := by
  rw [lead_apply, ← map_add]
  apply (Submodule.Quotient.eq _).mpr
  change atom (q * j l) - (atom q + diff (j l)) ∈ fil Q (c+1)
  have he : atom (q * j l) - (atom q + diff (j l)) = diff q * diff (j l) := by
    rw [← sub_sub, ← atom_diff, diff_eq q, sub_mul, one_mul]
  rw [he, Nat.add_comm]
  exact fil_mul (diff_mem_fil q) (h.weight l)

include h in
theorem marking (b : Module.Basis ι ℤ (Additive L)) :
    ∃ μ : Q → Poly ι, RightDiff.Van (c+1) μ ∧
      ∀ q l, μ (q * j l) = μ q + tagLinear b (Additive.ofMul l) := by
  obtain ⟨f, hf⟩ := extend_tagLinear b h.lead h.lead_injective
  let F := f.comp (fil Q (c+1)).mkQ
  refine ⟨fun q => F (atom q), van_from_linear F ?_, ?_⟩
  · intro z hz
    change f ((fil Q (c+1)).mkQ z) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hz, map_zero]
  · intro q l
    simp only [F, LinearMap.comp_apply, h.lead_shift q l, map_add, hf]

end Depth
end
end XG.Aug
