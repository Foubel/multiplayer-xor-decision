import AugLoops

/-!
Les morphismes du noyau vers un groupe commutatif se lisent sur les
arêtes. Cette propriété universelle fournit directement l'injectivité
requise après abélianisation, sous la forme duale employée dans (C1).
-/

namespace XG.Aug.Fox
noncomputable section
open scoped TensorProduct
open Rep

variable {F Q P : Type} [Group F] [Group Q] [CommGroup P] {π : F →* Q}
  {R : Subgroup F} (hR : ∀ x : F, π x = 1 ↔ x ∈ R)

namespace Reps

variable (s : Reps π) (f : R →* P)

def closed (q : Q) (g : F) : R :=
  ⟨s.loop q g, (hR _).mp (s.loop_proj q g)⟩

def read (q : Q) (g : F) : Additive P :=
  Additive.ofMul (f (s.closed hR q g))

theorem read_one (q : Q) : s.read hR f q 1 = 0 := by
  have he : s.closed hR q 1 = 1 := Subtype.ext (s.loop_one q)
  rw [read, he, map_one]
  rfl

theorem read_mul (q : Q) (x y : F) :
    s.read hR f q (x*y) = s.read hR f q x + s.read hR f (q*π x) y := by
  have he : s.closed hR q (x*y) = s.closed hR q x * s.closed hR (q*π x) y :=
    Subtype.ext (s.loop_mul q x y)
  rw [read, he, map_mul]
  rfl

theorem read_base (x : R) : s.read hR f 1 x = Additive.ofMul (f x) := by
  have he : s.closed hR 1 x = x := Subtype.ext (s.loop_base ((hR _).mpr x.property))
  rw [read, he]

def reading : fil F 1 ⊗[ℤ] ZR Q →ₗ[ℤ] Additive P :=
  (onAtoms (fun q => (extend (s.read hR f q)).comp (fil F 1).subtype)).comp
    (TensorProduct.comm ℤ _ _).toLinearMap

theorem reading_apply (x : F) (q : Q) :
    s.reading hR f (step x ⊗ₜ[ℤ] atom q) = s.read hR f q x := by
  change onAtoms (fun q => (extend (s.read hR f q)).comp (fil F 1).subtype)
    (atom q ⊗ₜ[ℤ] step x) = _
  rw [onAtoms_tmul]
  change extend (s.read hR f q) (diff x) = _
  rw [diff_eq, map_sub, ← atom_one, extend_atom, extend_atom, read_one, sub_zero]

theorem reading_invariant (g : F) (w : fil F 1 ⊗[ℤ] ZR Q) :
    s.reading hR f ((right π).shift.act g w) = s.reading hR f w := by
  induction w using step_tensor_induction with
  | base x z =>
    induction z using atom_induction with
    | zero => rw [TensorProduct.tmul_zero, map_zero]
    | add z w hz hw =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, hz, hw]
    | smul a z hz =>
      rw [TensorProduct.tmul_smul, map_smul, map_smul, map_smul, hz]
    | basis q =>
      have he : (ideal F).act g (step x) = step (g*x) - step g :=
        eq_sub_of_add_eq (step_mul g x).symm
      rw [tensor_act, right_act, ← atom_mul, he, TensorProduct.sub_tmul, map_sub,
        reading_apply, reading_apply, reading_apply, read_mul, map_inv, inv_mul_cancel_right,
        add_sub_cancel_left]
  | add z w hz hw => rw [map_add, map_add, map_add, hz, hw]

def evaluate : Full π →ₗ[ℤ] Additive P :=
  (right π).shift.desc (s.reading hR f) (s.reading_invariant hR f)

theorem evaluate_path (x : R) :
    s.evaluate hR f (path π x) = Additive.ofMul (f x) :=
  (s.reading_apply hR f x 1).trans (s.read_base hR f x)

end Reps

include hR in
theorem evaluate_exists (hp : Function.Surjective π) (f : R →* P) :
    ∃ t : Full π →ₗ[ℤ] Additive P, ∀ x : R, t (path π x) = Additive.ofMul (f x) :=
  ⟨(chooseReps π hp).evaluate hR f, (chooseReps π hp).evaluate_path hR f⟩

end
end XG.Aug.Fox
