import CycPvmLocal
import PvmKronecker

/-! Local projective matrices of possibly different sizes. The Born
probability is stated entirely in terms of their matrix entries and the
coordinates of the normalized, possibly entangled state. -/
namespace XG.Cyclic.Factor
noncomputable section
open Binary.Factor (Mat Idx Hilbert act_apply act_adjoint act_swap act_injective kronecker)

structure Measurement (D r : ℕ) [NeZero r] where
  P : ZMod r → Mat D
  total : ∑ a, P a = 1
  pair : ∀ a b, P a * P b = if a = b then P a else 0
  adj : ∀ a, (P a).conjTranspose = P a

structure Strategy (k n r : ℕ) [NeZero r] (d : Fin k → ℕ) where
  ξ : Hilbert d
  unit : ‖ξ‖ = 1
  measure : ∀ i : Fin k, Fin n → Measurement (d i) r

variable {k m n r D : ℕ} [NeZero r] {d : Fin k → ℕ}

theorem Measurement.inflated (i : Fin k) (B : Measurement (d i) r) :
    Projections (fun a => inflate d i (B.P a)) where
  adj a x y := by
    exact (act_adjoint i (B.P a) x y).trans (by rw [B.adj]; rfl)
  pair a b := by
    rw [← map_mul,B.pair]
    split <;> simp
  unit := by rw [← map_sum,B.total,map_one]

def Strategy.toPVM (M : Strategy k n r d) : PVM k n r (Hilbert d) where
  ξ := M.ξ
  unit := M.unit
  P i x a := inflate d i ((M.measure i x).P a)
  pvm i x := (M.measure i x).inflated i
  cross _ _ h _ _ _ _ := ContinuousLinearMap.ext (act_swap h _ _)

theorem Strategy.local (M : Strategy k n r (fun _ => D)) : M.toPVM.Local :=
  fun i x a => ⟨(M.measure i x).P a,fun _ _ => rfl⟩

private theorem measurement_of_local {M : PVM k n r (Space k D)} (h : M.Local)
    (hd : 0 < D) (i : Fin k) (x : Fin n) :
    ∃ B : Measurement D r, ∀ a, inflate (fun _ => D) i (B.P a) = M.P i x a := by
  let d : Fin k → ℕ := fun _ => D
  choose A hA using fun a => (inflate_iff i (M.P i x a)).mp (h i x a)
  have np : Nonempty (Idx d) := ⟨fun _ => ⟨0,hd⟩⟩
  have inj : Function.Injective (inflate d i) := act_injective i np
  have he (a : ZMod r) : inflate d i (A a) = M.P i x a := hA a
  refine ⟨⟨A,?_,?_,?_⟩,hA⟩
  · apply inj
    simp only [map_sum,he,(M.pvm i x).unit,map_one]
  · intro a b
    apply inj
    rw [map_mul,he,he,(M.pvm i x).pair]
    split <;> simp [he]
  · intro a
    apply inj
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    have H : inner ℂ (inflate d i (A a) u) v =
        inner ℂ u (inflate d i (A a).conjTranspose v) :=
      act_adjoint (d := d) i (A a) u v
    rw [← H,he,(M.pvm i x).adj]

theorem local_iff {M : PVM k n r (Space k D)} (hd : 0 < D) :
    M.Local ↔ ∃ S : Strategy k n r (fun _ => D), S.toPVM = M := by
  constructor
  · intro h
    choose B hB using measurement_of_local h hd
    refine ⟨⟨M.ξ,M.unit,B⟩,PVM.ext rfl ?_⟩
    funext i x a
    exact hB i x a
  · rintro ⟨S,rfl⟩
    exact S.local

namespace Strategy
variable (M : Strategy k n r d) (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ)

def probability (j : Fin m) (a : Fin k → ZMod r) : ℝ :=
  ∑ x : Idx d, ‖∑ y : Idx d, (∏ i, (M.measure i (q i j)).P (a i) (x i) (y i)) * M.ξ y‖^2

def clause (j : Fin m) : ℝ :=
  ∑ a : Fin k → ZMod r, if (∑ i, a i) = t j then M.probability q j a else 0

def win : ℝ := ∑ j, p j * M.clause q t j

theorem probability_eq (j : Fin m) (a : Fin k → ZMod r) :
    M.probability q j a = M.toPVM.probability q j a := by
  unfold probability PVM.probability
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (fun z : ℂ => ‖z‖^2)
    (kronecker (d := d) (fun i => (M.measure i (q i j)).P (a i)) M.ξ x).symm

theorem probability_nonneg (j : Fin m) (a : Fin k → ZMod r) :
    0 ≤ M.probability q j a := by
  rw [M.probability_eq]
  exact M.toPVM.probability_nonneg _ _ _

theorem probability_total (j : Fin m) : ∑ a, M.probability q j a = 1 := by
  simp only [M.probability_eq,M.toPVM.probability_total]

theorem clause_eq (j : Fin m) :
    M.clause q t j = M.toPVM.clause q t j := by
  simp only [clause,PVM.clause,M.probability_eq]

theorem win_eq : M.win q t p = M.toPVM.win q t p := by
  simp only [win,PVM.win,M.clause_eq]

theorem win_iff (hp : Law p) : M.win q t p = 1 ↔ ∀ e, M.clause q t e = 1 := by
  simp only [M.win_eq,M.toPVM.win_iff _ _ _ hp,M.clause_eq]

end Strategy

variable (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ)

def Perfect : Prop :=
  ∃ d : Fin k → ℕ, (∀ i, 0 < d i) ∧ ∃ M : Strategy k n r d, ∀ e, M.clause q t e = 1

def outcomes : Set ℝ :=
  {z | ∃ d : Fin k → ℕ, (∀ i, 0 < d i) ∧ ∃ M : Strategy k n r d, M.win q t p = z}

def value := sSup (outcomes q t p)

theorem perfect_iff (hp : Law p) : Perfect q t ↔ 1 ∈ outcomes q t p := by
  constructor
  · rintro ⟨d,hd,M,h⟩
    exact ⟨d,hd,M,(M.win_iff q t p hp).mpr h⟩
  · rintro ⟨d,hd,M,h⟩
    exact ⟨d,hd,M,(M.win_iff q t p hp).mp h⟩

theorem atDim (D : ℕ) :
    AtDim q t D ↔ 0 < D ∧ ∃ M : Strategy k n r (fun _ => D), ∀ e, M.clause q t e = 1 := by
  rw [atDim_iff]
  constructor
  · rintro ⟨hd,M,hL,hM⟩
    obtain ⟨S,rfl⟩ := (local_iff hd).mp hL
    exact ⟨hd,S,fun e => (S.clause_eq _ _ _).trans (hM e)⟩
  · rintro ⟨hd,S,hS⟩
    exact ⟨hd,S.toPVM,S.local,fun e => (S.clause_eq _ _ _).symm.trans (hS e)⟩

theorem perfect_of_tensor (h : TensorPerfect q t) : Perfect q t := by
  obtain ⟨D,hD⟩ := h
  obtain ⟨hd,M,hM⟩ := (atDim q t D).mp hD
  exact ⟨fun _ => D,fun _ => hd,M,hM⟩

#print axioms local_iff
#print axioms Strategy.probability_eq
#print axioms atDim
end
end XG.Cyclic.Factor
