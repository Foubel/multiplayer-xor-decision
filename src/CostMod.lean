import CostModLift

/-!
Le noyau entier et le noyau modulo 2^b ont la même image modulo deux
pour le nombre de bits indiqué. Le test ne demande aucun calcul de mineur.
-/
namespace XG.RatPoly
namespace Modular

theorem parity_val {b : ℕ} (hb : 0 < b) (x : ℤ) :
    (((x : ZMod (2^b)).val : ℕ) : ZMod 2) = (x : ZMod 2) := by
  let f : ZMod (2^b) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 hb.ne') _
  rw [← map_natCast f,ZMod.natCast_zmod_val,map_intCast]

variable {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ)

theorem lift_parity (d b : ℕ) (hA : ∀ j i, (A j i).natAbs ≤ 2^d)
    (hb : (Fintype.card J + 2)^2 * (d+1) ≤ b)
    (x : J → ZMod (2^b)) (hx : ∀ i, ∑ j, x j * (A j i : ZMod (2^b)) = 0) :
    ∃ z : J → ℤ, (∀ i, ∑ j, z j * A j i = 0) ∧
      ∀ j, (z j : ZMod 2) = ((x j).val : ZMod 2) := by
  let y (j : J) : ℤ := (x j).val
  have hy (i : I) : (2:ℤ)^b ∣ eval A y i := by
    have e : (eval A y i : ZMod (2^b)) = 0 := by
      simp only [eval,y,Int.cast_sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,hx]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  obtain ⟨z,hz,hz'⟩ := integer_lift A d b hA hb y hy
  exact ⟨z,hz,fun j => (hz' j).trans (Int.cast_natCast _)⟩

end Modular

/-- Une seule congruence à taille polynomiale suffit à tester l'annulation
d'une forme binaire sur le noyau entier. -/
theorem modular {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ)
    (u : J → ZMod 2) (d b : ℕ) (hA : ∀ j i, (A j i).natAbs ≤ 2^d)
    (hb : (Fintype.card J + 2)^2 * (d+1) ≤ b) :
    (∀ x : J → ℤ, (∀ i, ∑ j, x j * A j i = 0) → (∑ j, (x j : ZMod 2) * u j) = 0) ↔
    (∀ x : J → ZMod (2^b), (∀ i, ∑ j, x j * (A j i : ZMod (2^b)) = 0) →
      (∑ j, ((x j).val : ZMod 2) * u j) = 0) := by
  constructor
  · intro h x hx
    obtain ⟨z,hz,he⟩ := Modular.lift_parity A d b hA hb x hx
    simpa only [he] using h z hz
  · intro h x hx
    have hp : 0 < b := lt_of_lt_of_le (by positivity) hb
    have he (i : I) : ∑ j, (x j : ZMod (2^b)) * (A j i : ZMod (2^b)) = 0 := by
      simpa only [Int.cast_sum,Int.cast_mul,Int.cast_zero] using
        congrArg (fun z : ℤ => (z : ZMod (2^b))) (hx i)
    simpa only [Modular.parity_val hp] using h (fun j => x j) he

#print axioms XG.RatPoly.Modular.lift_parity
#print axioms XG.RatPoly.modular

end XG.RatPoly
