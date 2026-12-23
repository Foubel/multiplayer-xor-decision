import FiniteLift
import AugFoxFil
import ChainFree
import Mathlib.Algebra.Category.Grp.Injective

/-!
Les têtes d'un étage forment un réseau libre de type fini. Chaque
coordonnée entière s'étend à une fonction rationnelle sur le produit
des libres, avec une borne de degré donnée par l'étage.
-/

namespace XG.RatPoly.Lift
noncomputable section
open XG.Aug XG.FinDet RightDiff

abbrev Words (m : ℕ) := FreeGroup (Fin m)
abbrev Ambient (k n : ℕ) := Fin k → Words n

variable {k m n : ℕ} (q : Table k m n) (j : ℕ)

def rho : Words m →* Ambient k n :=
  MonoidHom.pi fun i => FreeGroup.map (q i)

theorem pi_delta {I G : Type} [Finite I] [Group G] {a : I → G}
    (h : ∀ i, a i ∈ delta G j) : a ∈ delta (I → G) j := by
  classical
  have := Fintype.ofFinite I
  suffices hh : ∀ S : Finset I, (fun i => if i ∈ S then a i else 1) ∈ delta (I → G) j by
    simpa using hh Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte]
    exact (delta (I → G) j).one_mem
  | @insert i S hi ih =>
    let e := MonoidHom.mulSingle (fun _ : I => G) i
    have eq : (fun r => if r ∈ insert i S then a r else 1) =
        e (a i) * (fun r => if r ∈ S then a r else 1) := by
      funext r
      by_cases hr : r = i
      · subst r
        simp [e, hi]
      · simp [e, hr]
    rw [eq]
    exact (delta _ _).mul_mem (delta_map e (h i)) ih

theorem rho_delta {w : Words m} (hw : w ∈ stage q j) :
    rho q w ∈ delta (Ambient k n) j :=
  pi_delta j fun i => (mem_stage q j).mp hw i

/-- La partie linéaire envoie un atome g sur les têtes de gᵢ−1.
On soustrait la projection triviale pour retirer le terme constant. -/
def headMap (k n j : ℕ) : ZR (Ambient k n) →ₗ[ℤ] Heads k n j :=
  LinearMap.pi fun i => (fil (Words n) (j+1)).mkQ.comp
    ((rmap (Pi.evalMonoidHom (fun _ : Fin k => Words n) i)).toLinearMap -
      (rmap (1 : Ambient k n →* Words n)).toLinearMap)

theorem headMap_rho (w : Words m) : headMap k n j (atom (rho q w)) = lead q j w := by
  funext i
  simp [headMap, lead, Aug.diff_eq, rho]

theorem headMap_zero {x : ZR (Ambient k n)} (hx : x ∈ fil (Ambient k n) (j+1)) :
    headMap k n j x = 0 := by
  funext i
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact (fil (Words n) _).sub_mem
    (fil_map (Pi.evalMonoidHom (fun _ : Fin k => Words n) i) hx)
    (fil_map (1 : Ambient k n →* Words n) hx)

abbrev Layers := (leadRange q j).toIntSubmodule

theorem finite_layers : Module.Finite ℤ (Layers q j) := by
  have : Module.Finite ℤ (Trunc (Words n) (j+1)) := finite_trunc _
  have : Module.Finite ℤ (Heads k n j) := by unfold Heads; infer_instance
  exact Module.Finite.of_injective (Layers q j).subtype Subtype.val_injective

theorem free_layers : Module.Free ℤ (Layers q j) := by
  have : Module.Free ℤ (Trunc (Words n) (j+1)) := freeTr_free _ _
  have : Module.Free ℤ (Heads k n j) := by unfold Heads; infer_instance
  exact XG.free_of_injective (Layers q j).subtype Subtype.val_injective

def vec (w : Words m) (hw : w ∈ stage q j) : Layers q j :=
  ⟨lead q j w, show lead q j w ∈ leadRange q j from ⟨w, hw, rfl⟩⟩

theorem coord_van (f : Layers q j →ₗ[ℤ] ℤ) :
    ∃ L : Ambient k n → ℚ, Van (j+1) L ∧
      ∀ (w : Words m) (hw : w ∈ stage q j),
        L (rho q w) = (f (vec q j w hw) : ℚ) := by
  let c := (Int.castAddHom ℚ).toIntLinearMap.comp f
  obtain ⟨d,hd⟩ := (Module.Baer.of_divisible ℚ).extension_property
    (Layers q j).subtype Subtype.val_injective c
  let l := d.comp (headMap k n j)
  refine ⟨fun g => l (atom g), van_from_linear l ?_, ?_⟩
  · intro x hx
    rw [show l x = d (headMap k n j x) from rfl, headMap_zero j hx, map_zero]
  · intro w hw
    change d (headMap k n j (atom (rho q w))) = _
    rw [headMap_rho]
    exact DFunLike.congr_fun hd (vec q j w hw)

end
end XG.RatPoly.Lift

