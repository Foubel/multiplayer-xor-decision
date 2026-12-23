import CycGram
import Mathlib.Data.Int.GCD

/-! The integer kernel and its modular reduction have exactly the same
residues modulo r once the indicated precision is reached. The stripping
lemma is adapted from Xor4/Uniform.lean, Fouad Belhia (Apache 2.0). -/
namespace XG.Cyclic
open RatPoly RatPoly.Modular

namespace LiftMod

theorem strip (b c s : ℕ) (hs : 0 < s) (h : s ≤ 2^c) :
    ∃ a : ℕ, b.Coprime a ∧ s ∣ b^c * a := by
  induction c generalizing s with
  | zero =>
    rw [pow_zero] at h
    obtain rfl : s = 1 := by omega
    exact ⟨1,by simp,one_dvd _⟩
  | succ c ih =>
    by_cases hco : b.Coprime s
    · exact ⟨s,hco,Nat.dvd_mul_left _ _⟩
    let l := Nat.gcd b s
    have hl : 2 ≤ l := by
      have hh : l ≠ 1 := hco
      have hn : l ≠ 0 := by
        intro he
        have h' : l ∣ s := Nat.gcd_dvd_right b s
        rw [he,zero_dvd_iff] at h'
        omega
      omega
    obtain ⟨t,ht⟩ := show l ∣ s from Nat.gcd_dvd_right b s
    rw [ht,pow_succ] at h
    have ht' : 0 < t := by by_contra! h'; rw [ht,Nat.eq_zero_of_le_zero h',mul_zero] at hs; omega
    have he : t ≤ 2^c := by
      have hh := Nat.mul_le_mul_right t hl
      omega
    obtain ⟨a,ha,hd⟩ := ih t ht' he
    refine ⟨a,ha,?_⟩
    rw [ht,pow_succ',mul_assoc]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) hd


variable {r : ℕ}

theorem multiplier {b : ℕ} (hb : 0 < b) (t : ℤ) (ht : t ≠ 0)
    (h : t.natAbs ≤ 2^(b-1)) :
    ∃ a c : ℤ, (a : ZMod r) = 1 ∧ a * (r:ℤ)^b = (r:ℤ)*c*t := by
  obtain ⟨a,ha,hd⟩ := strip r (b-1) _ (Int.natAbs_pos.mpr ht) h
  have he : t ∣ (r:ℤ)^(b-1) * a := by
    apply Int.natAbs_dvd.mp
    exact_mod_cast hd
  obtain ⟨c,hc⟩ := he
  refine ⟨a*Nat.gcdB r a,c*Nat.gcdB r a,?_,?_⟩
  · have hbez := Nat.gcd_eq_gcd_ab r a
    rw [ha.gcd_eq_one] at hbez
    have hz := congrArg (Int.cast : ℤ → ZMod r) hbez
    simp only [Int.cast_one,Int.cast_natCast,Nat.cast_one,Int.cast_add,Int.cast_mul,ZMod.natCast_self,
      zero_mul,zero_add] at hz
    rw [Int.cast_mul,Int.cast_natCast]
    exact hz.symm
  · calc
      _ = r * (((r:ℤ)^(b-1) * a) * Nat.gcdB r a) := by
        conv_lhs => rw [show b = b - 1 + 1 by omega,pow_succ]
        ring
      _ = _ := by rw [hc]; ring

variable {I J : Type} [Fintype J] (A : J → I → ℤ)

theorem integer_lift [Fintype I] (d b : ℕ) (hA : ∀ j i, (A j i).natAbs ≤ 2^d)
    (hb : (Fintype.card J + 2)^2 * (d+1) ≤ b)
    (x : J → ℤ) (hx : ∀ i, (r:ℤ)^b ∣ eval A x i) :
    ∃ z : J → ℤ, (∀ i, eval A z i = 0) ∧ ∀ j, (z j : ZMod r) = (x j : ZMod r) := by
  obtain ⟨k,rows,cols,hdet,hdetect⟩ := minor A
  have hpos : 0 < b := lt_of_lt_of_le (by positivity) hb
  obtain ⟨a,c,ha,hc⟩ := multiplier (r := r) hpos _ hdet (minor_bound A rows cols d b hA hb)
  let y (i : Fin k) := (hx (rows i)).choose
  have hy (i : Fin k) : eval A x (rows i) = (r:ℤ)^b * y i := (hx (rows i)).choose_spec
  obtain ⟨v,hv⟩ := cramer A rows cols y
  refine ⟨fun j => a*x j - ((r:ℤ)*c)*v j,hdetect _ ?_,?_⟩
  · intro i
    rw [eval_scaled_sub,hy,hv,← mul_assoc,hc,mul_assoc ((r:ℤ)*c),sub_self]
  · intro j
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,ha,
      Int.cast_natCast,ZMod.natCast_self,zero_mul,zero_mul,sub_zero,one_mul]

variable [NeZero r]

theorem residue_val {b : ℕ} (hb : 0 < b) (x : ℤ) :
    (((x : ZMod (r^b)).val : ℕ) : ZMod r) = (x : ZMod r) := by
  let f : ZMod (r^b) →+* ZMod r := ZMod.castHom (dvd_pow_self r hb.ne') _
  rw [← map_natCast f,ZMod.natCast_zmod_val,map_intCast]

variable [Fintype I]

theorem lift_residue (d b : ℕ) (hA : ∀ j i, (A j i).natAbs ≤ 2^d)
    (hb : (Fintype.card J + 2)^2 * (d+1) ≤ b)
    (x : J → ZMod (r^b)) (hx : ∀ i, ∑ j, x j * (A j i : ZMod (r^b)) = 0) :
    ∃ z : J → ℤ, (∀ i, ∑ j, z j * A j i = 0) ∧
      ∀ j, (z j : ZMod r) = ((x j).val : ZMod r) := by
  let y (j : J) : ℤ := (x j).val
  have hy (i : I) : (r:ℤ)^b ∣ eval A y i := by
    have e : (eval A y i : ZMod (r^b)) = 0 := by
      simp only [eval,y,Int.cast_sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,hx]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  obtain ⟨z,hz,hz'⟩ := integer_lift (r := r) A d b hA hb y hy
  exact ⟨z,hz,fun j => (hz' j).trans (Int.cast_natCast _)⟩

end LiftMod

variable {r : ℕ} [NeZero r]

theorem modular {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ)
    (u : J → ZMod r) (d b : ℕ) (hA : ∀ j i, (A j i).natAbs ≤ 2^d)
    (hb : (Fintype.card J + 2)^2 * (d+1) ≤ b) :
    (∀ x : J → ℤ, (∀ i, ∑ j, x j * A j i = 0) → (∑ j, (x j : ZMod r) * u j) = 0) ↔
    (∀ x : J → ZMod (r^b), (∀ i, ∑ j, x j * (A j i : ZMod (r^b)) = 0) →
      (∑ j, ((x j).val : ZMod r) * u j) = 0) := by
  constructor
  · intro h x hx
    obtain ⟨z,hz,he⟩ := LiftMod.lift_residue A d b hA hb x hx
    simpa only [he] using h z hz
  · intro h x hx
    have hp : 0 < b := lt_of_lt_of_le (by positivity) hb
    have he (i : I) : ∑ j, (x j : ZMod (r^b)) * (A j i : ZMod (r^b)) = 0 := by
      simpa only [Int.cast_sum,Int.cast_mul,Int.cast_zero] using
        congrArg (fun z : ℤ => (z : ZMod (r^b))) (hx i)
    simpa only [LiftMod.residue_val hp] using h (fun j => x j) he

variable {k m n : ℕ}

theorem mod_test (q : Table k m n) (t : Targets m r) (s : ℕ) :
    Test q t s ↔ ModTest q t s :=
  modular (gram q s) (labels k s t) (bits k s) (budget k m s) (gram_le q s)
    (card_le_budget k m s)


theorem valid_mod (q : Table k m n) (t : Targets m r) :
    Valid q t ↔ ModTest q t (degree k) :=
  (valid_test q t).trans (mod_test _ _ _)

#print axioms LiftMod.integer_lift
#print axioms valid_mod
end XG.Cyclic
