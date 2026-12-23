import AugFil
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-! A finite detector for modular augmentation congruences. No freeness of
the truncated group ring, Lie theory or bound on integer matrix entries is
needed. The degree filtration and finite generation suffice. -/
namespace XG.FinDet
noncomputable section
open XG.Aug

variable {E : Type} [Finite E]

theorem covers (E : Type) [Finite E] (s : ℕ) :
    ∃ C : Submodule ℤ (ZR (FreeGroup E)), C.FG ∧
      ∀ x, x ∈ C ⊔ fil (FreeGroup E) s := by
  induction s with
  | zero => exact ⟨⊥,Submodule.fg_bot,by simp⟩
  | succ s ih =>
    obtain ⟨D,hD,cover⟩ := ih
    let B (i : E) := D.map (LinearMap.mulRight ℤ (diff (FreeGroup.of i)))
    let C := Submodule.span ℤ {(1 : ZR (FreeGroup E))} ⊔ ⨆ i, B i
    let P := C ⊔ fil (FreeGroup E) (s+1)
    have one : (1 : ZR (FreeGroup E)) ∈ P :=
      (le_trans le_sup_left le_sup_left :
        Submodule.span ℤ {(1 : ZR (FreeGroup E))} ≤ P) (Submodule.subset_span rfl)
    have all (g : FreeGroup E) (z : ZR (FreeGroup E)) : z * diff g ∈ P := by
      induction g using FreeGroup.induction_on generalizing z with
      | one => simp
      | of i =>
        obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (cover z)
        rw [← e,add_mul]
        apply P.add_mem
        · exact (le_trans (le_iSup B i) (le_trans le_sup_right le_sup_left) : B i ≤ P)
            ⟨a,ha,rfl⟩
        · exact (le_sup_right : fil (FreeGroup E) (s+1) ≤ P) (fil_mul hb (diff_mem_fil _))
      | inv_of i ih =>
        have e := (mul_diff (FreeGroup.of i)⁻¹ (FreeGroup.of i)).symm
        rw [inv_mul_cancel,diff_one] at e
        rw [eq_neg_of_add_eq_zero_right e,mul_neg,← mul_assoc]
        exact P.neg_mem (ih _)
      | mul x y hx hy =>
        rw [mul_diff, mul_add,← mul_assoc]
        exact P.add_mem (hy _) (hx _)
    refine ⟨C,(Submodule.fg_span_singleton _).sup (Submodule.fg_iSup B (fun i => hD.map _)), ?_⟩
    intro x
    refine atom_induction (C := fun z => z ∈ P) x P.zero_mem
      (fun _ _ => P.add_mem) (fun c _ => P.smul_mem c) ?_
    intro g
    have hg := all g 1
    rw [one_mul,Aug.diff_eq] at hg
    simpa using P.add_mem hg one

variable {G : Type} [Group G]

abbrev Trunc (G : Type) [Group G] (s : ℕ) := ZR G ⧸ fil G s

theorem finite_trunc (s : ℕ) : Module.Finite ℤ (Trunc (FreeGroup E) s) := by
  obtain ⟨C,hC,h⟩ := covers E s
  have : Module.Finite ℤ C := Module.Finite.iff_fg.mpr hC
  refine Module.Finite.of_surjective ((fil (FreeGroup E) s).mkQ.comp C.subtype) ?_
  intro x
  obtain ⟨y,rfl⟩ := (fil (FreeGroup E) s).mkQ_surjective x
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (h y)
  refine ⟨⟨a,ha⟩, ?_⟩
  rw [map_add,Submodule.mkQ_apply _ b,(Submodule.Quotient.mk_eq_zero _).mpr hb,add_zero]
  rfl

def modI (G : Type) [Group G] (s b : ℕ) : Submodule ℤ (ZR G) where
  carrier := {x | ∃ y : ZR G, x - b • y ∈ fil G s}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x z ⟨y,hy⟩ ⟨w,hw⟩
    refine ⟨y+w, ?_⟩
    rw [smul_add,add_sub_add_comm]
    exact (fil G s).add_mem hy hw
  smul_mem' := by
    rintro a x ⟨y,hy⟩
    refine ⟨a • y, ?_⟩
    rw [smul_comm b a, ← smul_sub]
    exact (fil G s).smul_mem _ hy

variable {s b : ℕ}

theorem mem_modI {x : ZR G} : x ∈ modI G s b ↔ ∃ z : Trunc G s, (fil G s).mkQ x = b • z := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨(fil G s).mkQ y, ?_⟩
    rw [← map_nsmul]
    exact (Submodule.Quotient.eq _).mpr hy
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := (fil G s).mkQ_surjective z
    rw [← map_nsmul] at hz
    exact ⟨y,(Submodule.Quotient.eq _).mp hz⟩

theorem mod_left (a : ZR G) {x : ZR G} (h : x ∈ modI G s b) : a*x ∈ modI G s b := by
  obtain ⟨y,hy⟩ := h
  refine ⟨a*y,?_⟩
  rw [← mul_smul_comm,← mul_sub]
  exact fil_left _ hy

theorem mod_right {x : ZR G} (h : x ∈ modI G s b) (a : ZR G) : x*a ∈ modI G s b := by
  obtain ⟨y,hy⟩ := h
  refine ⟨y*a,?_⟩
  rw [← smul_mul_assoc,← sub_mul]
  exact fil_right hy _

def cong (G : Type) [Group G] (s b : ℕ) : Subgroup G where
  carrier := {g | diff g ∈ modI G s b}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change diff _ ∈ modI G s b
    rw [diff_mul]
    exact (modI G s b).add_mem (mod_right hx _) hy
  inv_mem' {x} hx := by
    change diff _ ∈ modI G s b
    have e := (mul_diff x⁻¹ x).symm
    rw [inv_mul_cancel,diff_one] at e
    rw [eq_neg_of_add_eq_zero_right e]
    exact (modI G s b).neg_mem (mod_left _ hx)

instance cong_normal : (cong G s b).Normal where
  conj_mem g h a := by
    change diff _ ∈ modI G s b
    have he : diff (a*g*a⁻¹) = atom a * diff g * atom a⁻¹ := by
      rw [Aug.diff_eq,Aug.diff_eq,mul_sub,mul_one,sub_mul,
        ← atom_mul, ← atom_mul, ← atom_mul,mul_inv_cancel,atom_one]
    rw [he]
    exact mod_right (mod_left _ h) _

theorem finite_cong (s b : ℕ) (hb : 0 < b) : Finite (FreeGroup E ⧸ cong (FreeGroup E) s b) := by
  let M := Trunc (FreeGroup E) s
  have : AddGroup.FG M := Module.Finite.iff_addGroup_fg.mp (finite_trunc s)
  let R : AddSubgroup M := (nsmulAddMonoidHom (α := M) b).range
  have : R.FiniteIndex := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg M hb.ne'
  let K := cong (FreeGroup E) s b
  let π := QuotientGroup.mk' K
  let a := Function.surjInv (QuotientGroup.mk'_surjective K)
  have ha (x) : π (a x) = x := Function.surjInv_eq (QuotientGroup.mk'_surjective K) x
  let v (g : FreeGroup E) : M := (fil (FreeGroup E) s).mkQ (atom g)
  refine Finite.of_injective (fun x => (↑(v (a x)) : M ⧸ R)) ?_
  intro x y he
  have hxy : -v (a x) + v (a y) ∈ R := QuotientAddGroup.eq.mp he
  have hmod : atom (a y) - atom (a x) ∈ modI (FreeGroup E) s b := by
    rw [mem_modI,map_sub,sub_eq_neg_add]
    obtain ⟨z,hz⟩ := hxy
    exact ⟨z,hz.symm⟩
  have hd : (a x)⁻¹ * a y ∈ K := by
    change diff _ ∈ modI _ _ _
    have H := mod_left (atom (a x)⁻¹) hmod
    rwa [mul_sub,← atom_mul,← atom_mul,inv_mul_cancel,atom_one,← Aug.diff_eq] at H
  exact (ha x).symm.trans ((QuotientGroup.eq.mpr hd).trans (ha y))

/-- The resulting finite quotient detects divisibility of the whole
augmentation vector in the truncated additive group. -/
theorem finite_test (E : Type) [Finite E] (s b : ℕ) (hb : 0 < b) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (p : FreeGroup E →* H),
      ∀ x, p x = 1 → ∃ z, (fil (FreeGroup E) s).mkQ (diff x) = b • z := by
  let K := cong (FreeGroup E) s b
  exact ⟨FreeGroup E ⧸ K, inferInstance, finite_cong _ _ hb, QuotientGroup.mk' K,
    fun x hx => mem_modI.mp ((QuotientGroup.eq_one_iff x).mp hx)⟩

end
end XG.FinDet
