import AugFoxFil
import AugNatural
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
Le quotient de dimension `Dim G c` est le groupe G/Δ_{c+1}.
La projection y identifie les tronqués de tout ordre au plus c+1.
Le noyau suivant, entre les indices c+1 et c, est central.
-/

namespace XG.Aug
noncomputable section

variable {G H D : Type} [Group G] [Group H] [Group D]

theorem exact_ker (π : G →* H) (hπ : Function.Surjective π) :
    Exact π.ker.subtype π where
  surj := hπ
  ker g := ⟨fun h => ⟨⟨g, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.property⟩

theorem rmap_mem_iff (π : G →* H) (hπ : Function.Surjective π) {s : ℕ}
    (hk : ∀ x, π x = 1 → diff x ∈ fil G s) (z : ZR G) :
    rmap π z ∈ fil H s ↔ z ∈ fil G s := by
  refine ⟨?_, fil_map π⟩
  intro hz
  obtain ⟨w, hw, he⟩ := fil_map_surjective π hπ hz
  have ht := (exact_ker π hπ).ker_le (show rmap π (z - w) = 0 by rw [map_sub, he, sub_self])
  have hs := kfilter π.ker.subtype (c := s) (fun x => hk x x.property) 1 ht
  rw [Nat.mul_one] at hs
  simpa only [sub_add_cancel] using Submodule.add_mem _ hs hw

theorem trMap_bijective (π : G →* H) (hπ : Function.Surjective π) {s : ℕ}
    (hk : ∀ x, π x = 1 → diff x ∈ fil G s) :
    Function.Bijective (trMap π s) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨z, rfl⟩ := (fil G s).mkQ_surjective y
    rw [trMap_proj, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((rmap_mem_iff π hπ hk z).mp hy)
  · intro y
    obtain ⟨w, rfl⟩ := (fil H s).mkQ_surjective y
    obtain ⟨z, rfl⟩ := rmap_surjective π hπ w
    exact ⟨(fil G s).mkQ z, rfl⟩

abbrev Dim (G : Type) [Group G] (c : ℕ) := G ⧸ delta G (c+1)

def dimProj (G : Type) [Group G] (c : ℕ) : G →* Dim G c :=
  QuotientGroup.mk' _

theorem dimProj_surj (G : Type) [Group G] (c : ℕ) :
    Function.Surjective (dimProj G c) := QuotientGroup.mk'_surjective _

theorem dimProj_one (c : ℕ) (g : G) :
    dimProj G c g = 1 ↔ diff g ∈ fil G (c+1) := QuotientGroup.eq_one_iff _

theorem dimProj_mem (c : ℕ) (z : ZR G) :
    rmap (dimProj G c) z ∈ fil (Dim G c) (c+1) ↔ z ∈ fil G (c+1) :=
  rmap_mem_iff (dimProj G c) (dimProj_surj G c) (fun x => (dimProj_one c x).mp) z

def dimTrEquiv (G : Type) [Group G] (c : ℕ) :
    Tr G (c+1) ≃ₗ[ℤ] Tr (Dim G c) (c+1) :=
  LinearEquiv.ofBijective _ (trMap_bijective (dimProj G c) (dimProj_surj G c)
    (fun x => (dimProj_one c x).mp))

def dimMap (f : G →* H) (c : ℕ) : Dim G c →* Dim H c :=
  QuotientGroup.map _ _ f (fun _ hx => delta_map f hx)

@[simp] theorem dimMap_proj (f : G →* H) (c : ℕ) (x : G) :
    dimMap f c (dimProj G c x) = dimProj H c (f x) := rfl

theorem dimMap_comp (f : G →* H) (g : H →* D) (c : ℕ) :
    (dimMap g c).comp (dimMap f c) = dimMap (g.comp f) c := by
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := dimProj_surj G c x
  rfl

@[simp] theorem dimMap_id (G : Type) [Group G] (c : ℕ) :
    dimMap (MonoidHom.id G) c = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := dimProj_surj G c x
  rfl

def descend (G : Type) [Group G] (c : ℕ) : Dim G (c+1) →* Dim G c :=
  QuotientGroup.map _ _ (MonoidHom.id G) (fun _ hx => delta_anti (Nat.le_succ _) hx)

@[simp] theorem descend_proj (c : ℕ) (x : G) :
    descend G c (dimProj G (c+1) x) = dimProj G c x := rfl

theorem descend_surj (G : Type) [Group G] (c : ℕ) :
    Function.Surjective (descend G c) := by
  intro x
  obtain ⟨g, rfl⟩ := dimProj_surj G c x
  exact ⟨dimProj G (c+1) g, rfl⟩

theorem descend_natural (f : G →* H) (c : ℕ) (x : Dim G (c+1)) :
    dimMap f c (descend G c x) = descend H c (dimMap f (c+1) x) := by
  obtain ⟨g, rfl⟩ := dimProj_surj G (c+1) x
  rfl

theorem dim_commute {c : ℕ} (x y : G) (hx : diff x ∈ fil G c) :
    dimProj G c x * dimProj G c y = dimProj G c y * dimProj G c x := by
  rw [← map_mul, ← map_mul]
  apply QuotientGroup.eq.mpr
  rw [mem_delta]
  have he : diff ((x*y)⁻¹ * (y*x)) =
      atom (x*y)⁻¹ * (diff y * diff x - diff x * diff y) := by
    have hu : diff y * diff x - diff x * diff y = atom (y*x) - atom (x*y) := by
      simp only [atom_mul, diff_eq, sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [hu, mul_sub, ← atom_mul, ← atom_mul, inv_mul_cancel, atom_one, diff_eq]
  rw [he]
  apply fil_left
  apply Submodule.sub_mem
  · rw [Nat.add_comm]; exact fil_mul (diff_mem_fil y) hx
  · exact fil_mul hx (diff_mem_fil y)

abbrev Layer (G : Type) [Group G] (c : ℕ) := ↥(descend G c).ker

def inc (G : Type) [Group G] (c : ℕ) : Layer G c →* Dim G (c+1) :=
  (descend G c).ker.subtype

theorem inc_injective (G : Type) [Group G] (c : ℕ) : Function.Injective (inc G c) :=
  Subtype.val_injective

theorem layer_rep {c : ℕ} (x : Layer G c) :
    ∃ g : G, diff g ∈ fil G (c+1) ∧ dimProj G (c+1) g = inc G c x := by
  obtain ⟨g, hg⟩ := dimProj_surj G (c+1) (inc G c x)
  refine ⟨g, (dimProj_one c g).mp ?_, hg⟩
  rw [← descend_proj, hg]
  exact x.property

theorem inc_central {c : ℕ} (x : Layer G c) (y : Dim G (c+1)) :
    inc G c x * y = y * inc G c x := by
  obtain ⟨g, hg, he⟩ := layer_rep x
  obtain ⟨w, rfl⟩ := dimProj_surj G (c+1) y
  rw [← he]
  exact dim_commute g w hg

instance layerCommGroup (G : Type) [Group G] (c : ℕ) : CommGroup (Layer G c) where
  mul_comm x y := inc_injective G c (inc_central x (inc G c y))

theorem layer_exact (G : Type) [Group G] (c : ℕ) : Exact (inc G c) (descend G c) :=
  exact_ker _ (descend_surj G c)

theorem layer_depth (G : Type) [Group G] (c : ℕ) : Depth (inc G c) (c+1) where
  weight x := by
    obtain ⟨g, hg, he⟩ := layer_rep x
    rw [← he, ← rmap_diff]
    exact fil_map _ hg
  separated x hx := by
    apply inc_injective G c
    obtain ⟨g, _, he⟩ := layer_rep x
    rw [← he, map_one, dimProj_one]
    rw [← he, ← rmap_diff] at hx
    exact (dimProj_mem _ _).mp hx

def layerMap (f : G →* H) (c : ℕ) : Layer G c →* Layer H c :=
  ((dimMap f (c+1)).comp (inc G c)).codRestrict (descend H c).ker (by
    intro x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← descend_natural]
    rw [show descend G c (inc G c x) = 1 from x.property, map_one])

@[simp] theorem inc_map (f : G →* H) (c : ℕ) (x : Layer G c) :
    inc H c (layerMap f c x) = dimMap f (c+1) (inc G c x) := rfl

theorem layerMap_comp (f : G →* H) (g : H →* D) (c : ℕ) :
    (layerMap g c).comp (layerMap f c) = layerMap (g.comp f) c := by
  apply MonoidHom.ext
  intro x
  apply inc_injective D c
  rw [MonoidHom.comp_apply, inc_map, inc_map, inc_map, ← dimMap_comp, MonoidHom.comp_apply]

@[simp] theorem layerMap_id (G : Type) [Group G] (c : ℕ) :
    layerMap (MonoidHom.id G) c = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  apply inc_injective G c
  rw [inc_map, dimMap_id, MonoidHom.id_apply, MonoidHom.id_apply]

theorem layer_square (f : G →* H) (c : ℕ) :
    Square (inc G c) (descend G c) (inc H c) (descend H c)
      (layerMap f c) (dimMap f (c+1)) (dimMap f c) where
  left := rfl
  right := MonoidHom.ext (descend_natural f c)

end
end XG.Aug
