import DepthDef
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
Les fonctions sur un groupe et leur prolongement ℤ-linéaire.
Dans tout le calcul, les groupes et les bases peuvent être infinis.
-/

namespace XG.Aug
noncomputable section

abbrev ZR (G : Type) := MonoidAlgebra ℤ G

variable {G : Type} [Group G] {M : Type} [AddCommGroup M]

def atom (g : G) : ZR G := MonoidAlgebra.single g 1

@[simp] theorem atom_one : atom (1 : G) = 1 := MonoidAlgebra.one_def.symm

theorem atom_mul (g h : G) : atom (g * h) = atom g * atom h := by
  simp only [atom, MonoidAlgebra.single_mul_single, mul_one]

theorem diff_eq (g : G) : diff g = atom g - 1 := rfl

theorem atom_diff (g h : G) : atom g * diff h = atom (g * h) - atom g := by
  rw [diff_eq, mul_sub, mul_one, atom_mul]

theorem atom_induction {C : ZR G → Prop} (x : ZR G)
    (zero : C 0) (add : ∀ x y, C x → C y → C (x + y))
    (smul : ∀ (c : ℤ) x, C x → C (c • x)) (basis : ∀ g, C (atom g)) :
    C x := by
  refine MonoidAlgebra.induction_linear x zero add ?_
  intro g n
  simpa only [atom, MonoidAlgebra.smul_single, zsmul_eq_mul, Int.cast_id, mul_one] using smul n _ (basis g)

def atomBasis (G : Type) [Group G] : Module.Basis G ℤ (ZR G) :=
  Module.Basis.ofRepr MonoidAlgebra.coeffAddEquiv.toIntLinearEquiv

@[simp] theorem atomBasis_apply (g : G) : atomBasis G g = atom g := rfl

theorem freeRing (G : Type) [Group G] : Module.Free ℤ (ZR G) :=
  Module.Free.of_basis (atomBasis G)

def extend (f : G → M) : ZR G →ₗ[ℤ] M := (atomBasis G).constr ℤ f

@[simp] theorem extend_atom (f : G → M) (g : G) : extend f (atom g) = f g :=
  Module.Basis.constr_basis (atomBasis G) ℤ f g

theorem atom_ext {f h : ZR G →ₗ[ℤ] M} (H : ∀ g, f (atom g) = h (atom g)) : f = h :=
  (atomBasis G).ext H

@[simp] theorem extend_linear (f : ZR G →ₗ[ℤ] M) :
    extend (fun g => f (atom g)) = f :=
  atom_ext (fun g => extend_atom _ g)

theorem extend_mul_diff (f : G → M) (z : ZR G) (x : G) :
    extend f (z * diff x) = extend (fun g => f (g*x) - f g) z := by
  induction z using atom_induction with
  | zero => simp
  | add s t hs ht => rw [add_mul, map_add, map_add, hs, ht]
  | smul n s hs => rw [smul_mul_assoc, map_smul, map_smul, hs]
  | basis g => rw [atom_diff, map_sub, extend_atom, extend_atom, extend_atom]

end
end XG.Aug
