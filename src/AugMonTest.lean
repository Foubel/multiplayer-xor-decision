import AugMono

/-!
Les a différences sur le produit associé à un multi-ensemble s de
cardinal a donnent exactement a! fois le monôme d'étiquette s.
Un produit de plus de a différences est annulé. Ceci donne la base
intégrale de `T L a`, puis servira au produit central.
-/

namespace XG.Aug
noncomputable section

variable {L Q R ι : Type} [Group Q] [CommRing R]

section Tests
variable [Group L] {j : L →* Q} {μ ψ : Q → R}

theorem test_k_zero {τ : L → R} (hμ : ∀ q l, μ (q * j l) = μ q + τ l)
    (hψ : ∀ q l, ψ (q * j l) = ψ q) {a n : ℕ} (h : n < a)
    {w : ZR Q} (hw : w ∈ Kpow j a) : test μ ψ n w = 0 := by
  induction a generalizing n w with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ a ih =>
    refine k_induction (C := fun z => test μ ψ n z = 0) hw ?_ ?_
    · intro z x hx
      refine fil_succ_induction (C := fun x => test μ ψ n (z * rmap j x) = 0) hx ?_ ?_ ?_ ?_
      · simp
      · intro x y hx hy
        rw [map_add, mul_add, map_add, hx, hy, zero_add]
      · intro c x hx
        rw [map_smul, mul_smul_comm, map_smul, hx, smul_zero]
      · intro y hy l
        rw [map_mul (rmap j), rmap_diff, ← mul_assoc]
        exact test_mul_diff_vanish (fun q => hμ q l) (fun q => hψ q l) n _
          (fun k hk => ih (Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ h)) (kprod j z hy))
    · intro x y hx hy; rw [map_add, hx, hy, zero_add]

theorem test_fil_zero {c r : ℕ} (hμ : RightDiff.Van (c+1) μ)
    (hψ : RightDiff.Van r ψ) (hr : 0 < r) (a : ℕ) {w : ZR Q}
    (hw : w ∈ fil Q (c*a+r)) : test μ ψ a w = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact (van_iff _ _).mp (RightDiff.product (c*a) d (van_pow hμ a) hψ) w hw

end Tests

variable [CommGroup L] (b : Module.Basis ι ℤ (Additive L))

theorem test_mono {j : L →* Q} {μ ψ : Q → Poly ι}
    (hμ : ∀ q l, μ (q * j l) = μ q + tagLinear b (Additive.ofMul l))
    (hψ : ∀ q l, ψ (q * j l) = ψ q)
    (s : Multiset ι) (z : ZR Q) :
    test μ ψ s.card (z * rmap j (mono b s)) =
      (s.card.factorial : Poly ι) * label s * extend ψ z := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [mono_cons, map_mul (rmap j), rmap_diff, ← mul_assoc, Multiset.card_cons,
      test_mul_diff_top (fun q => hμ q (b i).toMul) (fun q => hψ q (b i).toMul) _ _
        (fun k hk => test_k_zero hμ hψ hk (kprod j z (mono_mem b s))),
      ih, label_cons, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [show Additive.ofMul (b i).toMul = b i from rfl, tagLinear_basis]
    ring

private def direct (l : L) : Poly ι := tagLinear b (Additive.ofMul l)

private theorem direct_add (q l : L) :
    direct b (q * MonoidHom.id L l) = direct b q + tagLinear b (Additive.ofMul l) :=
  map_add (tagLinear b) (Additive.ofMul q) (Additive.ofMul l)

private theorem direct_zero (a : ℕ) (w : ZR L) (hw : w ∈ fil L (a+1)) :
    test (direct b) (fun _ => 1) a w = 0 := by
  have hk := kprod (MonoidHom.id L) 1 hw
  rw [rmap_id_apply, one_mul] at hk
  exact test_k_zero (direct_add b) (fun _ _ => rfl) (Nat.lt_succ_self _) hk

private def detect (a : ℕ) : T L a →ₗ[ℤ] Poly ι :=
  onSlice (test (direct b) (fun _ => 1) a) (direct_zero b a)

private theorem detect_cls {a : ℕ} (s : Tags ι a) :
    detect b a (clsMono b s) = (a.factorial : Poly ι) * label s := by
  have he := test_mono b (ψ := fun _ => 1) (direct_add b) (fun _ _ => rfl) s.val (atom 1)
  rw [extend_atom, atom_one, one_mul, rmap_id_apply, mul_one, s.property] at he
  exact he

theorem mono_independent (a : ℕ) : LinearIndependent ℤ (clsMono (a := a) b) := by
  refine independent_by _ (fun s => (pick s.val).comp (detect b a)) ?_ ?_
  · intro s
    rw [LinearMap.comp_apply, detect_cls]
    exact pick_factorial_ne_zero _ _
  · intro s t hst
    rw [LinearMap.comp_apply, detect_cls, pick_factorial,
      pick_other (fun he => hst (Subtype.ext he)), mul_zero]

def tBasis (a : ℕ) : Module.Basis (Tags ι a) ℤ (T L a) :=
  Module.Basis.mk (mono_independent b a) (mono_spanning b a)

@[simp] theorem tBasis_apply (a : ℕ) (s : Tags ι a) :
    tBasis b a s = clsMono b s :=
  Module.Basis.mk_apply _ _ _

theorem freeT (L : Type) [CommGroup L] [Module.Free ℤ (Additive L)] (a : ℕ) :
    Module.Free ℤ (T L a) :=
  Module.Free.of_basis (tBasis (Module.Free.chooseBasis ℤ (Additive L)) a)

end
end XG.Aug
