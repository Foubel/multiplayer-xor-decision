import ConeHorn
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Le défaut de la dernière couche et son passage dans un quotient abélien. -/
namespace XG

theorem alt_map {P Q : Type} [Group P] [Group Q] (f : P →* Q) (t : ℕ → P) (k : ℕ) :
    f (ConeStep.alt t k) = ConeStep.alt (fun i => f (t i)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ConeStep.alt, map_mul, map_inv, ih, ConeStep.alt]

namespace SimpOps
variable {A B : ℕ → Type} [∀ n, Group (A n)] [∀ n, Group (B n)]
variable (G : SimpOps B) {F : SimpOps A} {n : ℕ}

/-- Sous-groupe des dernières faces isolées, au degré n+1. -/
def boundaries (n : ℕ) : Subgroup (B (n+1)) where
  carrier := {x | ∃ u : B (n+2), (∀ i, i ≤ n+1 → G.d (n+1) i u = 1) ∧
                   G.d (n+1) (n+2) u = x}
  one_mem' := ⟨1, fun _ _ => map_one _, map_one _⟩
  mul_mem' := by
    rintro a b ⟨u,hu,ua⟩ ⟨v,hv,vb⟩
    refine ⟨u*v, ?_, by rw [map_mul, ua, vb]⟩
    intro i hi
    rw [map_mul, hu i hi, hv i hi, one_mul]
  inv_mem' := by
    rintro a ⟨u,hu,ua⟩
    refine ⟨u⁻¹, ?_, by rw [map_inv, ua]⟩
    intro i hi
    rw [map_inv, hu i hi, inv_one]

instance boundaries_normal (n : ℕ) : (G.boundaries n).Normal where
  conj_mem := by
    rintro a ⟨u,hu,ua⟩ g
    let x := G.s (n+1) (n+1) g
    have hx : G.d (n+1) (n+2) x = g := G.id1 _ _ (Nat.le_refl _) g
    refine ⟨x * u * x⁻¹, ?_, by rw [map_mul, map_mul, map_inv, ua, hx]⟩
    intro i hi
    rw [map_mul, map_mul, map_inv, hu i hi, mul_one, mul_inv_cancel]

theorem quotient_last (n : ℕ) :
    ConeStep.Last G.toOps n (QuotientGroup.mk' (G.boundaries n)) :=
  fun u hu => (QuotientGroup.eq_one_iff _).mpr ⟨u, hu, rfl⟩

variable {G}

/-- Une image commutative suffit pour invoquer (C1). -/
theorem KillAb.apply_comm {D : A (n+1) → Prop} (kill : F.KillAb n D)
    {P : Type} [Group P] (c : A (n+1) →* P) (hc : ∀ a b, c a * c b = c b * c a)
    (alt : ∀ y, ConeStep.alt (fun i => c (F.d (n+1) i y)) (n+2) = 1)
    (x : A (n+1)) (hx : D x) (cy : ∀ i, i ≤ n+1 → F.d n i x = 1) : c x = 1 := by
  let inst : CommGroup c.range := { (inferInstance : Group c.range) with
    mul_comm := by
      rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
      exact Subtype.ext (hc a b) }
  have alt' : ∀ y, ConeStep.alt (fun i => c.rangeRestrict (F.d (n+1) i y)) (n+2) = 1 := by
    intro y
    apply Subtype.ext
    change c.range.subtype (ConeStep.alt (fun i => c.rangeRestrict (F.d (n+1) i y)) (n+2)) = (1 : P)
    rw [alt_map]
    exact alt y
  exact congrArg Subtype.val (kill c.range c.rangeRestrict alt' x hx cy)

/-- L'argument de défaut. Deux cornes suffisent après la dernière couche stricte. -/
theorem obstruction [IsFreeGroup (A (n+1))] [IsFreeGroup (A (n+2))]
    (f : FaceMap F G) (hf : Strict f n)
    {D : A (n+1) → Prop} (kill : F.KillAb n D)
    (x : A (n+1)) (hx : D x) (cy : ∀ i, i ≤ n+1 → F.d n i x = 1) :
    f.map (n+1) x ∈ G.boundaries n := by
  obtain ⟨T, hr, ht⟩ := hf
  obtain ⟨U, ru, hu⟩ := next hr
  obtain ⟨V, _, hv⟩ := next ru
  let p := (G.d (n+1) (n+2)).comp U
  let q := (G.d (n+2) (n+3)).comp V
  have eq (a : A (n+1)) (i) (hi : i ≤ n+1) :
      G.d n i (f.map (n+1) a) = G.d n i (p a) := by
    unfold p
    rw [MonoidHom.comp_apply, G.dd n i (n+1) hi (Nat.le_refl _), hu i hi,
        ht, f.face n i hi]
  have np (i) (hi : i ≤ n+2) (y) : G.d (n+1) i (q y) = p (F.d (n+1) i y) := by
    unfold p q
    rw [MonoidHom.comp_apply, G.dd (n+1) i (n+2) hi (Nat.le_refl _),
        hv i hi, MonoidHom.comp_apply]
  let h := QuotientGroup.mk' (G.boundaries n)
  have last : ConeStep.Last G.toOps n h := G.quotient_last n
  let c := ConeStep.defect G.toOps h last (f.map (n+1)) p eq
  have cc (a b) : c a * c b = c b * c a := by
    have hz : ConeStep.Cycle G.toOps n (f.map (n+1) b * (p b)⁻¹) := by
      intro i hi
      rw [map_mul, map_inv, eq b i hi, mul_inv_cancel]
    exact ConeStep.central G.toOps h last _ hz (f.map (n+1) a * (p a)⁻¹)
  have alt : ∀ y, ConeStep.alt (fun i => c (F.d (n+1) i y)) (n+2) = 1 :=
    ConeStep.defect_alt G.toOps h last (f.map (n+1)) p eq (F.d (n+1))
      (f.map (n+2)) q (f.face (n+1)) np
  have val : c x = h (f.map (n+1) x) :=
    ConeStep.defect_on_cycle G.toOps h last (f.map (n+1)) p eq x (U x)
      (fun i hi => by rw [hu i hi, cy i hi, map_one]) rfl
  exact (QuotientGroup.eq_one_iff _).mp (val.symm.trans (kill.apply_comm c cc alt x hx cy))

end SimpOps
end XG
