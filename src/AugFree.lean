import AugN2

/-!
Les suites exactes des quotients réalisent la récurrence simultanée
de liberté. Elle donne tous les tronqués de tout groupe abélien libre
puis la montée d'une couche de profondeur c dans (N1).
-/

namespace XG.Aug
noncomputable section

variable {X : Type} [AddCommGroup X]

def fromSlice (A B : Submodule ℤ X) : Slice A B →ₗ[ℤ] (X ⧸ B) :=
  onSlice B.mkQ (fun _ hb => (Submodule.Quotient.mk_eq_zero B).mpr hb)

@[simp] theorem fromSlice_proj (A B : Submodule ℤ X) (x : A) :
    fromSlice A B (proj A B x) = B.mkQ x := rfl

theorem fromSlice_inj (A B : Submodule ℤ X) : Function.Injective (fromSlice A B) := by
  intro x y he
  obtain ⟨x, rfl⟩ := proj_surj A B x
  obtain ⟨y, rfl⟩ := proj_surj A B y
  exact (proj_eq _ _).mpr ((Submodule.Quotient.eq B).mp he)

theorem free_step {A B : Submodule ℤ X} (h : B ≤ A)
    [Module.Free ℤ (Slice A B)] [Module.Free ℤ (X ⧸ A)] :
    Module.Free ℤ (X ⧸ B) := by
  let p := B.mapQ A LinearMap.id (fun _ hx => h hx)
  have ep (x : X) : p (B.mkQ x) = A.mkQ x := rfl
  have hp : Function.Surjective p := by
    intro z
    obtain ⟨x, rfl⟩ := A.mkQ_surjective z
    exact ⟨B.mkQ x, ep x⟩
  refine free_extension (fromSlice A B) p (fromSlice_inj A B) hp ?_
  intro z
  constructor
  · obtain ⟨x, rfl⟩ := B.mkQ_surjective z
    rw [ep]
    intro hx
    exact ⟨proj A B ⟨x, (Submodule.Quotient.mk_eq_zero _).mp hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := proj_surj _ _ y
    rw [fromSlice_proj, ep]
    exact (Submodule.Quotient.mk_eq_zero _).mpr y.property

theorem free_top (X : Type) [AddCommGroup X] :
    Module.Free ℤ (X ⧸ (⊤ : Submodule ℤ X)) := by
  apply XG.free_of_injective (0 : (X ⧸ (⊤ : Submodule ℤ X)) →ₗ[ℤ] ℤ)
  intro x y _
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact (Submodule.Quotient.eq _).mpr Submodule.mem_top

section Abelian

variable {L Q : Type} [CommGroup L] [CommGroup Q]

theorem freeTr_comm (L : Type) [CommGroup L] [Module.Free ℤ (Additive L)] (r : ℕ) :
    Module.Free ℤ (Tr L r) := by
  induction r with
  | zero => exact free_top _
  | succ r ih =>
    let := freeT L r
    exact free_step (fil_anti (Nat.le_succ r))

theorem kill_constant (t : X) {w : ZR Q} (hw : w ∈ fil Q 1) :
    extend (fun _ => t) w = 0 := by
  rw [fil_one] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨q, rfl⟩ := hw
    rw [diff_eq, map_sub, ← atom_one, extend_atom, extend_atom, sub_self]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, zero_add]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

theorem abelian_separated (x : Q) (hx : diff x ∈ fil Q 2) : x = 1 := by
  let F := extend (fun q : Q => Additive.ofMul q)
  have he : ∀ z ∈ fil Q 2, F z = 0 := by
    intro z hz
    refine fil_succ_induction (C := fun z => F z = 0) hz (map_zero F) ?_ ?_ ?_
    · intro u v hu hv; rw [map_add, hu, hv, zero_add]
    · intro c v hv; rw [map_smul, hv, smul_zero]
    · intro w hw q
      rw [show F = _ from rfl, extend_mul_diff]
      have hq : (fun t : Q => Additive.ofMul (t*q) - Additive.ofMul t) =
          fun _ => Additive.ofMul q := by
        funext t
        exact add_sub_cancel_left (Additive.ofMul t) (Additive.ofMul q)
      rw [hq]
      exact kill_constant _ hw
  have h := he _ hx
  unfold F at h
  rw [diff_eq, map_sub, ← atom_one, extend_atom, extend_atom, sub_eq_zero] at h
  exact Additive.ofMul.injective h

theorem depth_one (j : L →* Q) (hj : Function.Injective j) : Depth j 1 where
  weight _ := diff_mem_fil _
  separated _ hl := hj ((abelian_separated _ hl).trans (map_one j).symm)

end Abelian

variable {L Q P : Type} [CommGroup L] [Group Q] [Group P]
  {j : L →* Q} {π : Q →* P} {c : ℕ}

theorem freeTr_step [Module.Free ℤ (Additive L)] (e : Exact j π) (h : Depth j c)
    (hc : 0 < c) (hp : ∀ r, 0 < r → Module.Free ℤ (Tr P r)) (m : ℕ) :
    Module.Free ℤ (Tr Q m) := by
  let J := fun a => Kpow j a ⊔ fil Q m
  have terminal (a : ℕ) (ha : m ≤ c*a) : J a = fil Q m :=
    sup_eq_right.mpr ((kfilter j h.weight a).trans (fil_anti ha))
  have lift (a : ℕ) : Module.Free ℤ (ZR Q ⧸ J a) := by
    induction a with
    | zero =>
      have he : J 0 = ⊤ := by simp [J]
      rw [he]
      exact free_top _
    | succ a ih =>
      by_cases ha : m ≤ c*a
      · rw [terminal a ha] at ih
        rw [terminal (a+1) (ha.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))]
        exact ih
      have hs : Module.Free ℤ (Slice (J a) (J (a+1))) := by
        have hr : 0 < m - c*a := Nat.sub_pos_of_lt (Nat.lt_of_not_ge ha)
        let := hp _ hr
        have hf := free_firstTr e h a hr
        rw [Nat.add_sub_of_le (Nat.le_of_not_ge ha)] at hf
        exact hf
      exact free_step (A := J a) (B := J (a+1)) (sup_le_sup (kanti j (Nat.le_succ _)) le_rfl)
  have he := lift m
  rw [terminal m (Nat.le_mul_of_pos_left _ hc)] at he
  exact he

end
end XG.Aug
