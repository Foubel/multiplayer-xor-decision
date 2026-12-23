import PointedOrigin
import Lattices

/-! The two word maps for an actual base clause. Both maps use the
original letters. There is no auxiliary generator. -/
namespace XG.Cyclic.Origin
noncomputable section

open Pointed (Away readAt gen)

variable {m n k : ℕ}

def remove (o : Fin m) : FreeGroup (Fin m) →* FreeGroup (Away o) :=
  Pointed.erase (Equiv.optionSubtypeNe o)

def insert (o : Fin m) : FreeGroup (Away o) →* FreeGroup (Fin m) :=
  Pointed.encode (Equiv.optionSubtypeNe o)

@[simp] theorem remove_of (o x : Fin m) : remove o (FreeGroup.of x) = gen o x := by
  by_cases h : x = o
  · subst x
    rw [Pointed.gen_self]
    exact Pointed.erase_of (Equiv.optionSubtypeNe o) none
  · let e : Away o := ⟨x,h⟩
    rw [show gen o x = FreeGroup.of e from Pointed.gen_coe o e]
    exact Pointed.erase_of (Equiv.optionSubtypeNe o) (some e)

@[simp] theorem insert_of (o : Fin m) (e : Away o) :
    insert o (FreeGroup.of e) = FreeGroup.of e.val * (FreeGroup.of o)⁻¹ :=
  Pointed.encode_of (Equiv.optionSubtypeNe o) e

@[simp] theorem insert_gen (o x : Fin m) :
    insert o (gen o x) = FreeGroup.of x * (FreeGroup.of o)⁻¹ := by
  by_cases h : x = o
  · subst x
    simp
  · let e : Away o := ⟨x,h⟩
    rw [show gen o x = FreeGroup.of e from Pointed.gen_coe o e, insert_of]

@[simp] theorem remove_insert (o : Fin m) (w : FreeGroup (Away o)) :
    remove o (insert o w) = w :=
  Pointed.erase_encode (Equiv.optionSubtypeNe o) w

theorem remove_count (o : Fin m) (w : FreeGroup (Fin m)) (e : Away o) :
    (exponents _ (remove o w)).toAdd e = (exponents _ w).toAdd e.val :=
  Pointed.erase_count (Equiv.optionSubtypeNe o) w e

theorem insert_count (o : Fin m) (w : FreeGroup (Away o)) (e : Away o) :
    (exponents _ (insert o w)).toAdd e.val = (exponents _ w).toAdd e := by
  rw [← remove_count,remove_insert]

variable (q : Table k m n) (o : Fin m)

theorem read_remove (i : Fin k) (w : FreeGroup (Fin m)) :
    readAt o q i (remove o w) = remove (q i o) (FreeGroup.map (q i) w) := by
  have H : (readAt o q i).comp (remove o) =
      (remove (q i o)).comp (FreeGroup.map (q i)) := by
    apply FreeGroup.ext_hom
    intro x
    simp [Pointed.readAt_gen]
  exact DFunLike.congr_fun H w

theorem read_insert (i : Fin k) (w : FreeGroup (Away o)) :
    FreeGroup.map (q i) (insert o w) = insert (q i o) (readAt o q i w) := by
  have H : (FreeGroup.map (q i)).comp (insert o) =
      (insert (q i o)).comp (readAt o q i) := by
    apply FreeGroup.ext_hom
    intro x
    rw [← Pointed.gen_coe o x,MonoidHom.comp_apply,MonoidHom.comp_apply,
      Pointed.readAt_gen,insert_gen,insert_gen,map_mul,map_inv]
    simp
  exact DFunLike.congr_fun H w

/-- Total signed number of letters. Unpointed readings preserve it. -/
def weight (m : ℕ) : FreeGroup (Fin m) →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd 1

theorem weight_map (f : Fin m → Fin n) (w : FreeGroup (Fin m)) :
    weight n (FreeGroup.map f w) = weight m w := by
  have H : (weight n).comp (FreeGroup.map f) = weight m := by
    apply FreeGroup.ext_hom
    intro x
    simp [weight]
  exact DFunLike.congr_fun H w

theorem weight_insert (w : FreeGroup (Away o)) : weight m (insert o w) = 1 := by
  have H : (weight m).comp (insert o) = 1 := by
    apply FreeGroup.ext_hom
    intro x
    simp [weight]
  exact DFunLike.congr_fun H w

theorem weight_sum (w : FreeGroup (Fin m)) :
    (weight m w).toAdd = ∑ e, (exponents _ w).toAdd e := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of e => simp [weight,exponents]
  | inv_of e ih => simp only [map_inv,toAdd_inv,Pi.neg_apply,Finset.sum_neg_distrib,ih]
  | mul x y hx hy =>
    simp only [map_mul,toAdd_mul,Pi.add_apply,Finset.sum_add_distrib,hx,hy]

theorem weight_exact (hk : 0 < k) {w : FreeGroup (Fin m)} (h : exactWord q w) :
    weight m w = 1 := by
  let i : Fin k := ⟨0,hk⟩
  rw [← weight_map (q i),h i,map_one]

theorem weight_deep (hk : 0 < k) {s : ℕ} (hs : 2 ≤ s)
    {w : FreeGroup (Fin m)} (h : deepWord q s w) : weight m w = 1 := by
  let i : Fin k := ⟨0,hk⟩
  rw [← weight_map (q i)]
  exact delta2_zero _ (delta_anti hs ((delta_deep (by omega : 0 < s)).mpr (h i)))

end
end XG.Cyclic.Origin
