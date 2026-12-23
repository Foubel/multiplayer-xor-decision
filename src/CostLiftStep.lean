import CostLiftReduce
import CostShift

/-!
Le relèvement du score est d'abord défini sur un sous-ensemble des mots.
Pour ajouter une coordonnée, on utilise une substitution de même degré
et une correction linéaire en cette coordonnée.
-/

namespace XG.RatPoly.Lift
noncomputable section
open XG.Aug XG.FinDet RightDiff

variable {k m n : ℕ} (q : Table k m n) (t : Targets m) (s : ℕ)

def Represents (D : Words m → Prop) : Prop :=
  ∃ P : Ambient k n → ℚ, Van (s+1) P ∧ ∀ w, D w →
    ∃ z : ℤ, P (rho q w) = (z : ℚ) ∧ (z : ZMod 2) = (score t w).toAdd

def bit (w : Words m) : ℤ := ZMod.cast (score t w).toAdd

theorem bit_cast (w : Words m) : (bit t w : ZMod 2) = (score t w).toAdd :=
  ZMod.intCast_zmod_cast _

theorem bit_correct (w y : Words m) (a z : ℤ)
    (hz : (z : ZMod 2) = (score t (w * y⁻¹ ^ a)).toAdd) :
    ((z + a * bit t y : ℤ) : ZMod 2) = (score t w).toAdd := by
  rw [Int.cast_add, Int.cast_mul, bit_cast, hz, map_mul, map_zpow, map_inv,
    toAdd_mul, toAdd_zpow, toAdd_inv, zsmul_eq_mul, mul_neg, add_assoc,
    neg_add_cancel, add_zero]

theorem van_scale {G : Type} [Group G] {j : ℕ} (hj : j ≤ s) {L : G → ℚ}
    (hL : Van (j+1) L) (c : ℚ) : Van (s+1) (fun g => L g * c) := by
  have hs : Van (s+1) L := (van_iff _ _).mpr fun x hx =>
    (van_iff _ _).mp hL x (fil_anti (Nat.succ_le_succ hj) hx)
  exact product s 0 hs (constant 0 c)

variable {q t s} {I : Type} {j : ℕ} (b : Module.Basis I ℤ (Layers q j))

theorem face_insert [DecidableEq I] (hj : 0 < j) (hs : j ≤ s) (i : I) (S : Finset I)
    (h : Represents q t s (face b S)) :
    Represents q t s (face b (insert i S)) := by
  obtain ⟨P,hP,hval⟩ := h
  obtain ⟨L,hL,hcoord⟩ := coord_van q j (b.coord i)
  obtain ⟨y,hy,ey⟩ := basis_word b i
  have hdir := rho_delta q j ((stage q j).inv_mem hy)
  obtain ⟨Q,hQ,hshift⟩ := shift hj hP hL hdir
  refine ⟨Q + (fun g => L g * bit t y), plus hQ (van_scale s hs hL _), ?_⟩
  rintro w ⟨hw,hw'⟩
  let a := b.coord i (vec q j w hw)
  obtain ⟨z,hz,hbit⟩ := hval _ (face_remove b hy ey hw hw')
  refine ⟨z + a * bit t y, ?_, bit_correct t w y a z hbit⟩
  rw [Pi.add_apply, hshift _ a (hcoord w hw), ← map_zpow, ← map_mul, hz,
    Int.cast_add, Int.cast_mul]
  rw [hcoord w hw]

end
end XG.RatPoly.Lift

