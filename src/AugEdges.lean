import AugSimRep

/-!
Arêtes de Fox et phrase de chemin dans les coinvariants.
La seconde variable porte l'action à droite inversée. Pour un élément
g du groupe, déplacer le point de départ d'une arête par π(g) revient
à multiplier sa première coordonnée par [g] à gauche.
-/

namespace XG.Aug.Fox
noncomputable section
open scoped TensorProduct
open Rep

variable {F Q F' Q' : Type} [Group F] [Group Q] [Group F'] [Group Q']
  (π : F →* Q)

def right : Rep F (ZR Q) where
  act x := LinearMap.mulRight ℤ (atom (π x⁻¹))
  unit z := by rw [LinearMap.mulRight_apply, inv_one, map_one, atom_one, mul_one]
  mul g h z := by simp only [LinearMap.mulRight_apply, mul_inv_rev, map_mul, atom_mul, mul_assoc]

def coeff (m : ℕ) : Rep F (fil Q m) where
  act x := (((right π).act x).comp (fil Q m).subtype).codRestrict _
    (fun z => fil_right z.property _)
  unit z := Subtype.ext ((right π).unit z)
  mul g h z := Subtype.ext ((right π).mul g h z)

@[simp] theorem right_act (x : F) (z : ZR Q) :
    (right π).act x z = z * atom (π x⁻¹) := rfl

@[simp] theorem coeff_act (m : ℕ) (x : F) (z : fil Q m) :
    ((coeff π m).act x z : ZR Q) = (z : ZR Q) * atom (π x⁻¹) := rfl

abbrev Full := (right π).shift.Coin
abbrev Filtered (m : ℕ) := (coeff π m).shift.Coin

theorem sub_respects (m : ℕ) :
    (coeff π m).Respects (right π) (MonoidHom.id F) (fil Q m).subtype :=
  fun _ _ => rfl

def includeF (m : ℕ) : Filtered π m →ₗ[ℤ] Full π :=
  (coeff π m).shift.cmap (right π).shift _ _
    ((ideal F).respects_id.tensor (sub_respects π m))

theorem includeF_inj [IsFreeGroup F] (m : ℕ) [Module.Free ℤ (Tr Q m)] :
    Function.Injective (includeF π m) := by
  let s := freeSplitting F
  exact (s.tensor (coeff π m)).cmap_injective (s.tensor (right π)) _
    ((ideal F).respects_id.tensor (sub_respects π m))
    (tensor_sub_injective (fil F 1) (fil Q m)) (s.tensor_compatible _ _ _)

def edge (g : F) (z : ZR Q) : Full π := (right π).piece g z
def symbol (q : Q) (g : F) : Full π := edge π g (atom q)
def path (g : F) : Full π := symbol π 1 g
def filteredEdge (m : ℕ) (g : F) (z : fil Q m) : Filtered π m := (coeff π m).piece g z

theorem edge_def (g : F) (z : ZR Q) : edge π g z =
    (right π).shift.toCoin (step g ⊗ₜ[ℤ] z) := rfl

theorem sym_def (q : Q) (g : F) :
    symbol π q g = (right π).shift.toCoin (step g ⊗ₜ[ℤ] atom q) := rfl

theorem filteredEdge_def (m : ℕ) (g : F) (z : fil Q m) :
    filteredEdge π m g z = (coeff π m).shift.toCoin (step g ⊗ₜ[ℤ] z) := rfl

@[simp] theorem include_edge (m : ℕ) (g : F) (z : fil Q m) :
    includeF π m (filteredEdge π m g z) = edge π g z := rfl

@[simp] theorem sym_one (q : Q) : symbol π q 1 = 0 := by
  rw [sym_def, step_one, TensorProduct.zero_tmul, map_zero]

@[simp] theorem path_one : path π 1 = 0 := sym_one π 1

theorem balance (q : Q) (g x : F) :
    (right π).shift.toCoin ((ideal F).act g (step x) ⊗ₜ[ℤ] atom q) = symbol π (q * π g) x := by
  rw [sym_def, ← toCoin_act (right π).shift g (step x ⊗ₜ[ℤ] atom (q * π g)),
    tensor_act, right_act, ← atom_mul, map_inv, mul_inv_cancel_right]

theorem sym_mul (q : Q) (x y : F) :
    symbol π q (x*y) = symbol π (q * π x) y + symbol π q x := by
  rw [sym_def, step_mul, TensorProduct.add_tmul, map_add, balance, sym_def π q x]

theorem path_mul (x y : F) : path π (x*y) = symbol π (π x) y + path π x := by
  rw [path, sym_mul, one_mul, path]

theorem loop_mul {x : F} (hx : π x = 1) (y : F) :
    path π (x*y) = path π x + path π y := by
  rw [path_mul, hx, add_comm]
  rfl

theorem loop_inv {x : F} (hx : π x = 1) : path π x⁻¹ = -(path π x) := by
  have he := loop_mul π hx x⁻¹
  rw [mul_inv_cancel, path_one] at he
  exact eq_neg_of_add_eq_zero_right he.symm

theorem sym_induction {C : Full π → Prop} (x : Full π) (zero : C 0)
    (base : ∀ q g, C (symbol π q g))
    (add : ∀ x y, C x → C y → C (x + y))
    (smul : ∀ (c : ℤ) x, C x → C (c • x)) : C x := by
  induction x using (right π).piece_induction with
  | base g z =>
    induction z using atom_induction with
    | zero => rwa [map_zero]
    | add z w hz hw => rw [map_add]; exact add _ _ hz hw
    | smul a z hz => rw [map_smul]; exact smul _ _ hz
    | basis q => exact base q g
  | add z w hz hw => exact add _ _ hz hw

section Naturality
variable {π} {π' : F' →* Q'} {f : F →* F'} {k : Q →* Q'} (hs : k.comp π = π'.comp f)

include hs in
theorem right_respects : (right π).Respects (right π') f (rmap k).toLinearMap := by
  intro g z
  change rmap k (z * atom (π g⁻¹)) = rmap k z * atom (π' (f g)⁻¹)
  have he : k (π g⁻¹) = π' (f g⁻¹) := DFunLike.congr_fun hs _
  rw [map_mul, rmap_atom, he, map_inv]

include hs in
theorem coeff_respects (m : ℕ) :
    (coeff π m).Respects (coeff π' m) f (linFil k m) :=
  fun g z => Subtype.ext (right_respects hs g z)

def mapF (hs : k.comp π = π'.comp f) : Full π →ₗ[ℤ] Full π' :=
  (right π).shift.cmap (right π').shift _ _
    ((ideal_respects f).tensor (right_respects hs))

def mapFiltered (hs : k.comp π = π'.comp f) (m : ℕ) :
    Filtered π m →ₗ[ℤ] Filtered π' m :=
  (coeff π m).shift.cmap (coeff π' m).shift _ _
    ((ideal_respects f).tensor (coeff_respects hs m))

@[simp] theorem mapF_edge (x : F) (z : ZR Q) :
    mapF hs (edge π x z) = edge π' (f x) (rmap k z) := by
  rw [edge_def, mapF, cmap_toCoin, tmap_tmul, linFil_step]
  rfl

@[simp] theorem mapF_sym (q : Q) (x : F) :
    mapF hs (symbol π q x) = symbol π' (k q) (f x) := by
  rw [symbol, mapF_edge, rmap_atom]
  rfl

@[simp] theorem mapF_path (x : F) : mapF hs (path π x) = path π' (f x) := by
  rw [path, mapF_sym, map_one]
  rfl

@[simp] theorem mapFiltered_edge (m : ℕ) (x : F) (z : fil Q m) :
    mapFiltered hs m (filteredEdge π m x z) = filteredEdge π' m (f x) (linFil k m z) := by
  rw [filteredEdge_def, mapFiltered, cmap_toCoin, tmap_tmul, linFil_step]
  rfl

theorem include_natural (m : ℕ) (x : Filtered π m) :
    mapF hs (includeF π m x) = includeF π' m (mapFiltered hs m x) := by
  induction x using (coeff π m).piece_induction with
  | base g z =>
    change mapF hs (includeF π m (filteredEdge π m g z)) =
      includeF π' m (mapFiltered hs m (filteredEdge π m g z))
    rw [include_edge, mapF_edge, mapFiltered_edge, include_edge, linFil_coe]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

end Naturality
end
end XG.Aug.Fox
