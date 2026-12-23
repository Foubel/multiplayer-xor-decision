import CostModBound
import Mathlib.Data.ZMod.Basic

/-!
Le facteur impair est obtenu par une spécialisation de l'argument de
Decision4, Xor4/Uniform.lean, par Foubel (Apache-2.0). La correction de
Cramer ne change aucune des coordonnées modulo deux.
-/
namespace XG.RatPoly.Modular

private theorem strip (c s : ℕ) (hs : 0 < s) (h : s ≤ 2^c) :
    ∃ a : ℕ, Odd a ∧ s ∣ 2^c * a := by
  induction c generalizing s with
  | zero =>
    rw [pow_zero] at h
    obtain rfl : s = 1 := by omega
    exact ⟨1,by simp,one_dvd _⟩
  | succ c ih =>
    by_cases hd : 2 ∣ s
    · obtain ⟨t,rfl⟩ := hd
      rw [pow_succ'] at h
      obtain ⟨a,ha,he⟩ := ih t (by omega) (by omega)
      refine ⟨a,ha,?_⟩
      rw [pow_succ',mul_assoc]
      exact Nat.mul_dvd_mul_left 2 he
    · exact ⟨s,Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using hd),
        Nat.dvd_mul_left _ _⟩

theorem odd_multiplier {b : ℕ} (hb : 0 < b) (t : ℤ) (ht : t ≠ 0)
    (h : t.natAbs ≤ 2^(b-1)) :
    ∃ a c : ℤ, (a : ZMod 2) = 1 ∧ a * (2:ℤ)^b = 2*c*t := by
  obtain ⟨a,ha,hd⟩ := strip (b-1) _ (Int.natAbs_pos.mpr ht) h
  have he : t ∣ (2:ℤ)^(b-1) * a := by
    apply Int.natAbs_dvd.mp
    exact_mod_cast hd
  obtain ⟨c,hc⟩ := he
  refine ⟨a,c,?_,?_⟩
  · obtain ⟨k,rfl⟩ := ha
    rw [Int.cast_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      show (2 : ZMod 2) = 0 by decide,zero_mul,zero_add]
  · calc
      _ = 2 * ((2:ℤ)^(b-1) * a) := by
        conv_lhs => rw [show b = b - 1 + 1 by omega,pow_succ]
        ring
      _ = _ := by rw [hc]; ring

variable {I J : Type} [Fintype J] (A : J → I → ℤ)

theorem eval_scaled_sub (x y : J → ℤ) (a c : ℤ) (i : I) :
    eval A (fun j => a*x j - c*y j) i = a * eval A x i - c * eval A y i := by
  simp only [eval,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

/-- Relèvement d'une solution entière modulo 2^b à une solution exacte
ayant le même vecteur de parités. Le multiplicateur et la correction
entière servent seulement à la preuve. -/
theorem integer_lift [Fintype I] (d b : ℕ) (hA : ∀ j i, (A j i).natAbs ≤ 2^d)
    (hb : (Fintype.card J + 2)^2 * (d+1) ≤ b)
    (x : J → ℤ) (hx : ∀ i, (2:ℤ)^b ∣ eval A x i) :
    ∃ z : J → ℤ, (∀ i, eval A z i = 0) ∧ ∀ j, (z j : ZMod 2) = (x j : ZMod 2) := by
  obtain ⟨k,rows,cols,hdet,hdetect⟩ := minor A
  have hpos : 0 < b := lt_of_lt_of_le (by positivity) hb
  obtain ⟨a,c,ha,hc⟩ := odd_multiplier hpos _ hdet (minor_bound A rows cols d b hA hb)
  let y (i : Fin k) := (hx (rows i)).choose
  have hy (i : Fin k) : eval A x (rows i) = (2:ℤ)^b * y i := (hx (rows i)).choose_spec
  obtain ⟨v,hv⟩ := cramer A rows cols y
  refine ⟨fun j => a*x j - (2*c)*v j,hdetect _ ?_,?_⟩
  · intro i
    rw [eval_scaled_sub,hy,hv,← mul_assoc,hc,mul_assoc (2*c),sub_self]
  · intro j
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,ha,
      Int.cast_ofNat,show (2 : ZMod 2) = 0 by decide,zero_mul,zero_mul,sub_zero,one_mul]

#print axioms XG.RatPoly.Modular.integer_lift
end XG.RatPoly.Modular
