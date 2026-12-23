import AugFil

/- Right differences in directions of integral augmentation depth j. -/
namespace XG.RatPoly
open RightDiff Aug

variable {G : Type} [Group G]

theorem constant (m : ℕ) (c : ℚ) :
    Van (m+1) (fun _ : G => c) := by
  rw [Van]
  intro x
  have he : D x (fun _ : G => c) = 0 := by
    funext g
    simp [D]
  rw [he]
  exact vanZero _

theorem drop {n j : ℕ} {P : G → ℚ} (hP : Van n P) {y : G} (hy : y ∈ delta G j) :
    Van (n-j) (D y P) := by
  rw [van_iff]
  intro z hz
  exact (extend_mul_diff P z y).symm.trans <|
    (van_iff n P).mp hP _ (fil_anti (show n ≤ n-j+j by omega) (fil_mul hz (mem_delta.mp hy)))

namespace Newton

def iter (P : G → ℚ) (y : G) : ℕ → G → ℚ
  | 0 => P
  | r+1 => D y (iter P y r)

theorem iter_next (P : G → ℚ) (y : G) (r : ℕ) :
    iter P y (r+1) = iter (D y P) y r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iter, ih, iter]

theorem iter_van {n j : ℕ} {P : G → ℚ} (hP : Van n P) {y : G} (hy : y ∈ delta G j)
    (r : ℕ) : Van (n-j*r) (iter P y r) := by
  induction r with
  | zero => simpa only [iter, Nat.mul_zero, Nat.sub_zero] using hP
  | succ r ih =>
    rw [iter, Nat.mul_succ, ← Nat.sub_sub]
    exact drop ih hy

end Newton
end XG.RatPoly
