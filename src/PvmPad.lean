import PvmFactors

/-! Plongement d'une mesure projective locale sur un facteur plus grand.
Le complément donne l'issue false avec certitude. -/
namespace XG.Binary.Factor
noncomputable section

variable {d D : ℕ} (e : Fin d ↪ Fin D)

def pad (A : Mat d) (c : ℂ) : Mat D := by
  classical
  exact Matrix.of fun i j =>
    if h : i ∈ Set.range e then
      if g : j ∈ Set.range e then A h.choose g.choose else 0
    else if i = j then c else 0

variable (A : Mat d) (c : ℂ)

theorem pad_in (i j : Fin d) : pad e A c (e i) (e j) = A i j := by
  classical
  have h : e i ∈ Set.range e := ⟨i,rfl⟩
  have g : e j ∈ Set.range e := ⟨j,rfl⟩
  rw [pad,Matrix.of_apply,dite_eq_left h,dite_eq_left g,e.injective h.choose_spec,e.injective g.choose_spec]

theorem pad_right (i : Fin d) {j : Fin D} (h : j ∉ Set.range e) :
    pad e A c (e i) j = 0 := by
  classical
  rw [pad,Matrix.of_apply,dite_eq_left (show e i ∈ Set.range e from ⟨i,rfl⟩),dite_eq_right h]

theorem pad_left {i : Fin D} (h : i ∉ Set.range e) (j : Fin D) :
    pad e A c i j = if i = j then c else 0 := by
  classical
  rw [pad,Matrix.of_apply,dite_eq_right h]

theorem pad_mul (B : Mat d) (w : ℂ) :
    pad e A c * pad e B w = pad e (A * B) (c*w) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hj
      rw [pad_in,Matrix.mul_apply]
      symm
      exact Fintype.sum_of_injective e e.injective _ _
        (fun z hz => by rw [pad_right _ _ _ _ hz,zero_mul])
        (fun z => by rw [pad_in,pad_in])
    · rw [pad_right _ _ _ _ hj]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : z ∈ Set.range e
      · obtain ⟨z,rfl⟩ := hz
        rw [pad_right _ _ _ _ hj,mul_zero]
      rw [pad_right _ _ _ _ hz,zero_mul]
  · simp only [pad_left _ _ _ hi,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    split <;> simp

theorem pad_adjoint :
    (pad e A c).conjTranspose = pad e A.conjTranspose (star c) := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hj
      rw [pad_in,pad_in,Matrix.conjTranspose_apply]
    have hn : j ≠ e i := fun h => hj ⟨i,h.symm⟩
    rw [pad_left _ _ _ hj,pad_right _ _ _ _ hj,ite_eq_right hn,star_zero]
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hj
      have hn : i ≠ e j := fun h => hi ⟨j,h.symm⟩
      rw [pad_left _ _ _ hi,pad_right _ _ _ _ hi,ite_eq_right hn,star_zero]
    rw [pad_left _ _ _ hi,pad_left _ _ _ hj]
    by_cases h : i = j <;> simp [h, Ne.symm]

theorem pad_total {A B : Mat d} (h : A + B = 1) :
    pad e A 1 + pad e B 0 = 1 := by
  ext i j
  rw [Matrix.add_apply,Matrix.one_apply]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hj
      rw [pad_in,pad_in,← Matrix.add_apply,h,Matrix.one_apply]
      simp
    have hn : e i ≠ j := fun h => hj ⟨i,h⟩
    rw [pad_right _ _ _ _ hj,pad_right _ _ _ _ hj,ite_eq_right hn,add_zero]
  · simp [pad_left _ _ _ hi]

def Measurement.enlarge (M : Measurement d) : Measurement D where
  P b := pad e (M.P b) (if b then 0 else 1)
  total := pad_total e M.total
  idem b := by rw [pad_mul,M.idem]; cases b <;> simp
  adj b := by rw [pad_adjoint,M.adj]; cases b <;> simp

#print axioms XG.Binary.Factor.Measurement.enlarge
end
end XG.Binary.Factor
