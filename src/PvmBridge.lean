import PvmBorn

/-!
Le jeu binaire usuel, exprimé avec des mesures projectives et la règle
de Born, a le même ensemble de scores, la même valeur commutante et les
mêmes dimensions de réalisation parfaite tensorielle que dans Goals.
-/
namespace XG.Binary
noncomputable section

variable {k m n d : ℕ}

def OnCoord (i : Fin k) (U : Space k d → Space k d) : Prop :=
  ∃ A : Fin d → Fin d → ℂ, ∀ (v : Space k d) (a : BasisIdx k d),
    U v a = ∑ b, A (a i) b * v (Function.update a i b)

namespace OnCoord
variable {i : Fin k} {U T : Space k d → Space k d}

theorem ident (i : Fin k) : OnCoord (d := d) i id := by
  refine ⟨fun a b => if a = b then 1 else 0, fun v a => ?_⟩
  simp

theorem add (h : OnCoord i U) (g : OnCoord i T) : OnCoord i (fun v => U v + T v) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := g
  refine ⟨fun x y => A x y + B x y, fun v a => ?_⟩
  change U v a + T v a = _
  rw [hA,hB,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => (add_mul _ _ _).symm

theorem sub (h : OnCoord i U) (g : OnCoord i T) : OnCoord i (fun v => U v - T v) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := g
  refine ⟨fun x y => A x y - B x y, fun v a => ?_⟩
  change U v a - T v a = _
  rw [hA,hB,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => (sub_mul _ _ _).symm

theorem smul (h : OnCoord i U) (c : ℂ) : OnCoord i (fun v => c • U v) := by
  obtain ⟨A,hA⟩ := h
  refine ⟨fun x y => c * A x y, fun v a => ?_⟩
  change c * U v a = _
  rw [hA,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm

end OnCoord

def Local (M : PVM k n (Space k d)) : Prop :=
  ∀ i x b, OnCoord i (M.P i x b)

theorem local_ofPlay {M : Play k n (Space k d)} (h : XG.Local M) :
    Local (ofPlay M) := by
  intro i x b
  have g : OnCoord i (M.U i x) := h i x
  cases b
  · exact ((OnCoord.ident i).add g).smul (2 : ℂ)⁻¹
  · exact ((OnCoord.ident i).sub g).smul (2 : ℂ)⁻¹

theorem local_iff (M : PVM k n (Space k d)) : Local M ↔ XG.Local M.toPlay := by
  constructor
  · intro h i x
    exact (h i x false).sub (h i x true)
  · intro h
    rw [← ofPlay_toPlay M]
    exact local_ofPlay h

variable (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

def outcomes : Set ℝ :=
  {z | ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : CompleteSpace V) (M : PVM k n V), M.win q t p = z}

def commutingValue := sSup (outcomes q t p)

def TensorPerfect : Prop :=
  ∃ (d : ℕ), 0 < d ∧ ∃ M : PVM k n (Space k d), Local M ∧
    ∀ e, M.clause q t e = 1

theorem outcomes_eq (hp : Law p) : outcomes q t p = XG.outcomes q t p := by
  ext z
  constructor
  · rintro ⟨V,g,i,c,M,rfl⟩
    exact ⟨V,g,i,c,M.toPlay,(M.win_eq q t p hp).symm⟩
  · rintro ⟨V,g,i,c,M,rfl⟩
    refine ⟨V,g,i,c,ofPlay M,?_⟩
    rw [(ofPlay M).win_eq q t p hp,toPlay_ofPlay]

theorem commutingValue_eq (hp : Law p) :
    commutingValue q t p = XG.commutingValue q t p :=
  congrArg sSup (outcomes_eq q t p hp)

theorem tensor_dim_iff (d : ℕ) :
    (∃ M : PVM k n (Space k d), Local M ∧ ∀ e, M.clause q t e = 1) ↔
    (∃ M : Play k n (Space k d), XG.Local M ∧
      ∀ e, M.joint q e M.v = phase (t e) • M.v) := by
  constructor
  · rintro ⟨M,h,hM⟩
    exact ⟨M.toPlay,(local_iff M).mp h,fun e => (M.perfect_iff q t e).mp (hM e)⟩
  · rintro ⟨M,h,hM⟩
    refine ⟨ofPlay M,local_ofPlay h,fun e => ((ofPlay M).perfect_iff q t e).mpr ?_⟩
    rw [toPlay_ofPlay]
    exact hM e

theorem tensor_iff : TensorPerfect q t ↔ XG.TensorPerfect q t :=
  exists_congr fun d => and_congr_right fun _ => tensor_dim_iff q t d

theorem finite_realization (F : XG.FiniteRealization) (hp : Law p) :
    commutingValue q t p = 1 ↔ TensorPerfect q t := by
  rw [commutingValue_eq q t p hp,tensor_iff]
  exact F q t p hp

theorem decides (f : Algorithm) (h : XG.Decides f) (hp : Law p) :
    (f q t = true ↔ commutingValue q t p = 1) ∧ (f q t = true ↔ TensorPerfect q t) := by
  rw [commutingValue_eq q t p hp,tensor_iff]
  exact h q t p hp

#print axioms XG.Binary.local_iff
#print axioms XG.Binary.outcomes_eq
#print axioms XG.Binary.tensor_dim_iff
#print axioms XG.Binary.decides
end
end XG.Binary
