import AugFox

/-!
Le calcul de Fox abaisse exactement d'un cran la filtration. Il réalise
le tronqué d'ordre n+1 comme ℤ ⊕ ⨁_{i : ι} Tr F n. On obtient la liberté
des tronqués en rang arbitraire, sans développer les séries inverses.
-/

namespace XG.Aug
noncomputable section

variable {ι F G : Type} [Group F] [Group G]

theorem endpoint_fil (v : ι → G) {n : ℕ} (w : ι →₀ ZR G)
    (hw : ∀ i, w i ∈ fil G n) : endpoint v w ∈ fil G (n+1) := by
  rw [endpoint, Finsupp.lsum_apply, Finsupp.sum]
  exact Submodule.sum_mem _ (fun i _ => fil_mul (hw i) (diff_mem_fil _))

theorem endpoint_aug (v : ι → G) (w : ι →₀ ZR G) : endpoint v w ∈ fil G 1 :=
  endpoint_fil v (n := 0) w (fun _ => Submodule.mem_top)

variable (b : FreeGroupBasis ι F)

theorem fox_fil {n : ℕ} {z : ZR F} (hz : z ∈ fil F (n+1)) (i : ι) :
    fox b z i ∈ fil F n := by
  refine fil_succ_induction (C := fun z => fox b z i ∈ fil F n) hz ?_ ?_ ?_ ?_
  · rw [map_zero, Finsupp.zero_apply]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add, Finsupp.add_apply]
    exact Submodule.add_mem _ hx hy
  · intro a x hx
    rw [map_smul, Finsupp.smul_apply]
    exact Submodule.smul_mem _ _ hx
  · intro x hx g
    rw [fox_mul_diff, Finsupp.smul_apply, smul_eq_mul]
    exact fil_right hx _

theorem fox_fil_iff (n : ℕ) (z : ZR F) :
    z ∈ fil F (n+1) ↔ eps F z = 0 ∧ ∀ i, fox b z i ∈ fil F n := by
  constructor
  · intro hz
    exact ⟨eps_zero (fil_anti (Nat.succ_pos _) hz), fox_fil b hz⟩
  · rintro ⟨he, h⟩
    have hh := endpoint_fil b (fox b z) h
    rw [endpoint_fox, he, zero_smul, sub_zero] at hh
    exact hh

theorem track_fil_iff (n : ℕ) (g : F) :
    diff g ∈ fil F (n+1) ↔ ∀ i, track b g i ∈ fil F n := by
  rw [fox_fil_iff b, eps_zero (diff_mem_fil g), fox_diff, and_iff_right rfl]

def coeffMap (ι : Type) (F : Type) [Group F] (n : ℕ) :
    (ι →₀ ZR F) →ₗ[ℤ] (ι →₀ Tr F n) :=
  Finsupp.mapRange.linearMap (fil F n).mkQ

theorem coeffMap_apply (n : ℕ) (v : ι →₀ ZR F) (i : ι) :
    coeffMap ι F n v i = (fil F n).mkQ (v i) := rfl

theorem coeffMap_surj (ι F : Type) [Group F] (n : ℕ) :
    Function.Surjective (coeffMap ι F n) :=
  Finsupp.mapRange_surjective _ (map_zero (fil F n).mkQ) (Submodule.mkQ_surjective _)

def foxPair (n : ℕ) : ZR F →ₗ[ℤ] ℤ × (ι →₀ Tr F n) :=
  (eps F).prod ((coeffMap ι F n).comp (fox b))

theorem foxPair_apply (n : ℕ) (z : ZR F) :
    foxPair b n z = (eps F z, coeffMap ι F n (fox b z)) := rfl

theorem foxPair_zero (n : ℕ) (z : ZR F) :
    foxPair b n z = 0 ↔ z ∈ fil F (n+1) := by
  rw [foxPair_apply, fox_fil_iff b]
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h, fun i => ?_⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg (fun w => w.2 i) h)
  · rintro ⟨he, hz⟩
    exact Prod.ext he (Finsupp.ext (fun i => (Submodule.Quotient.mk_eq_zero _).mpr (hz i)))

theorem foxPair_surj (n : ℕ) : Function.Surjective (foxPair b n) := by
  rintro ⟨a, y⟩
  obtain ⟨w, rfl⟩ := coeffMap_surj ι F n y
  refine ⟨a • (1 : ZR F) + endpoint b w, ?_⟩
  have he : eps F 1 = 1 := by rw [← atom_one, eps_atom]
  rw [foxPair_apply, map_add, map_smul, he, eps_zero (endpoint_aug b w), add_zero,
    smul_eq_mul, mul_one, map_add, map_smul, fox_one, smul_zero, zero_add, fox_endpoint]

def foxTr (n : ℕ) : Tr F (n+1) →ₗ[ℤ] ℤ × (ι →₀ Tr F n) :=
  (fil F (n+1)).liftQ (foxPair b n) (fun z hz => (foxPair_zero b n z).mpr hz)

@[simp] theorem foxTr_apply (n : ℕ) (z : ZR F) :
    foxTr b n ((fil F (n+1)).mkQ z) = foxPair b n z := rfl

theorem foxTr_bijective (n : ℕ) : Function.Bijective (foxTr b n) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨z, rfl⟩ := (fil F (n+1)).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((foxPair_zero b n z).mp hx)
  · intro y
    obtain ⟨z, rfl⟩ := foxPair_surj b n y
    exact ⟨(fil F (n+1)).mkQ z, rfl⟩

def foxEquiv (n : ℕ) : Tr F (n+1) ≃ₗ[ℤ] ℤ × (ι →₀ Tr F n) :=
  LinearEquiv.ofBijective _ (foxTr_bijective b n)

theorem freeTr_free (F : Type) [Group F] [IsFreeGroup F] (n : ℕ) :
    Module.Free ℤ (Tr F n) := by
  induction n with
  | zero => exact free_top _
  | succ n ih =>
    exact Module.Free.of_equiv (foxEquiv (IsFreeGroup.basis F) n).symm

end
end XG.Aug
