import AugFoxSim
import ConeDepth

/-!
Le calcul de Fox entraîne (C1) à partir de la seule borne d'homologie
des puissances des idéaux d'augmentation sur les quotients de dimension.
La preuve ne suppose aucune compatibilité des bases des groupes libres.
-/

namespace XG
noncomputable section
open Chain Aug

namespace Aug.Fox

theorem alt_vanish {M : Type} [AddCommGroup M] (t : ℕ → M) (k : ℕ)
    (h : ∀ i, i < k → t i = 0) : Chain.alt t k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Chain.alt_succ, h k (Nat.lt_succ_self _), smul_zero, add_zero]
    exact ih (fun i hi => h i (by omega))

theorem alt_read {P : Type} [CommGroup P] (t : ℕ → P) (k : ℕ) :
    Chain.alt (fun i => Additive.ofMul (t i)) (k+1) =
      (-1 : ℤ)^k • Additive.ofMul (ConeStep.alt t k) := by
  induction k with
  | zero => rw [Chain.alt_one, ConeStep.alt, pow_zero, one_smul]
  | succ k ih =>
    rw [Chain.alt_succ, ih, ConeStep.alt]
    rw [ofMul_mul, ofMul_inv, ← sub_eq_add_neg]
    rw [smul_sub, pow_succ, mul_neg_one, neg_smul, neg_smul]
    abel

variable (A : GS) (free : ∀ n, IsFreeGroup (A.G n)) (v : HDim A)

include free v in
theorem kill_trace (n c m : ℕ) (hc : 0 < c) (hm : c*((n+1)+1) < m+1)
    {P : Type} [CommGroup P] (f : delta (A.G (n+1)) (c+1) →* P)
    (hf : ∀ y : delta (A.G (n+2)) (c+1),
      ConeStep.alt (fun i => f (coneRes (c+1) (A.d (n+1) i) y)) (n+2) = 1)
    (x : delta (A.G (n+1)) (c+1)) (hx : (x : A.G (n+1)) ∈ delta (A.G (n+1)) (m+1))
    (dx : ∀ i, i ≤ n+1 → A.d n i x = 1) : f x = 1 := by
  obtain ⟨z, he⟩ := tracePath_depth A c m (n+1) x hx
  have cz : (deepEdges A c m).Cycle (n+1) z := by
    rw [Sim.cycle_succ, Sim.bd, Chain.alt_apply]
    apply alt_vanish
    intro i hi
    apply inclusion_inj A c m free n
    rw [← (inclusion A c m).nat n i (by omega), he, tracePath_face,
      dx i (by omega), tracePath_one, map_zero]
  have hz := tracePath_boundary A c m _ z x he
  obtain ⟨w, hw, hwz⟩ := kernel_exact A c m free v hc (n+1) hm z hz cz
  obtain ⟨y, hy⟩ := tracePath_kernel A c m (n+2) w hw
  have hxy : (allEdges A c).bd (n+1) (tracePath A c (n+2) y) = tracePath A c (n+1) x := by
    rw [hy, (inclusion A c m).bd, hwz, he]
  obtain ⟨t, ht⟩ := tracePath_evaluate A c (n+1) f
  have ev := congrArg t hxy
  rw [ht, Sim.bd, Chain.alt_apply, Chain.map_alt] at ev
  have er : Chain.alt (fun i => t ((allEdges A c).d (n+1) i (tracePath A c (n+2) y))) (n+1+2) =
      Chain.alt (fun i => Additive.ofMul (f (coneRes (c+1) (A.d (n+1) i) y))) (n+2+1) := by
    apply Chain.alt_congr
    intro i _
    rw [tracePath_face]
    exact ht (coneRes (c+1) (A.d (n+1) i) y)
  rw [er, alt_read, hf y] at ev
  change (-1 : ℤ)^(n+2) • (0 : Additive P) = Additive.ofMul (f x) at ev
  rw [smul_zero] at ev
  exact Additive.ofMul.injective ev.symm

end Aug.Fox

namespace SimpOps

variable {B : ℕ → Type} [∀ n, Group (B n)] (F : SimpOps B) [∀ n, IsFreeGroup (B n)]

theorem c1_of_hdim (v : HDim (ofOps F)) : F.C1 := by
  intro n h hh
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  intro P _ f hf x hx dx
  have hx' : (x : B (n+1)) ∈ delta (B (n+1)) (c*((n+1)+1)+1) := by
    rw [coneA, Nat.succ_sub_one, Nat.mul_comm, Nat.add_comm 1] at hx
    exact hx
  exact Fox.kill_trace (ofOps F) (fun n => inferInstanceAs (IsFreeGroup (B n))) v n c
    (c*((n+1)+1)) (by omega) (Nat.lt_succ_self _) f hf x hx'
    (fun i hi => congrArg Subtype.val (dx i hi))

end SimpOps
end
end XG
