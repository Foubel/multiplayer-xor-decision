import PvmMain
import PvmEmbed
import PvmKronecker

/-!
Le modèle par facteurs de dimensions distinctes a exactement le même
ensemble de scores que celui à dimension commune. Énoncé de la décision
directement pour des matrices projectives orthogonales locales.
-/
namespace XG.Binary.Factor
noncomputable section

variable {k m n : ℕ} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

def outcomes : Set ℝ :=
  {z | ∃ d : Fin k → ℕ, (∀ i, 0 < d i) ∧ ∃ M : Strategy k n d, M.win q t p = z}

def value := sSup (outcomes q t p)

def Perfect : Prop :=
  ∃ d : Fin k → ℕ, (∀ i, 0 < d i) ∧ ∃ M : Strategy k n d, ∀ j, M.clause q t j = 1

theorem outcomes_eq : outcomes q t p = tensorOutcomes q t p := by
  ext z
  constructor
  · rintro ⟨d,hd,M,rfl⟩
    let D := 1 + Finset.univ.sup d
    have le (i : Fin k) : d i ≤ D :=
      (Finset.le_sup (f := d) (Finset.mem_univ _)).trans (Nat.le_add_left _ _)
    let e (i : Fin k) : Fin (d i) ↪ Fin D := Fin.castLEEmb (le i)
    refine ⟨D,Nat.add_pos_left (by decide : 0 < 1) _,(M.enlarge e).toPVM,(M.enlarge e).local,?_⟩
    rw [M.win_enlarge,M.win_eq]
  · rintro ⟨D,hD,M,hM,rfl⟩
    obtain ⟨S,rfl⟩ := (local_iff hD).mp hM
    exact ⟨fun _ => D,fun _ => hD,S,S.win_eq _ _ _⟩

theorem value_eq : value q t p = tensorValue q t p :=
  congrArg sSup (outcomes_eq q t p)

theorem perfect_iff (hp : Law p) : Perfect q t ↔ 1 ∈ outcomes q t p := by
  constructor
  · rintro ⟨d,hd,M,hM⟩
    refine ⟨d,hd,M,?_⟩
    simpa [Strategy.win,hM] using hp.2
  · rintro ⟨d,hd,M,hM⟩
    rw [M.win_eq] at hM
    exact ⟨d,hd,M,fun j => (M.clause_eq _ _ _).trans ((M.toPVM.win_iff q t p hp).mp hM j)⟩

theorem perfect_eq (hp : Law p) : Perfect q t ↔ TensorPerfect q t := by
  rw [perfect_iff q t p hp,outcomes_eq,← tensor_perfect_iff q t p hp]

theorem certificate (hp : Law p) :
    (decideXor q t = true ↔ commutingValue q t p = 1) ∧
    (commutingValue q t p = 1 ↔ value q t p = 1) ∧
    (value q t p = 1 ↔ 1 ∈ outcomes q t p) ∧
    (1 ∈ outcomes q t p ↔ Perfect q t) := by
  rw [value_eq,outcomes_eq,perfect_eq q t p hp]
  exact ⟨(decision q t p hp).1,(tensor_value_one q t p hp).symm,
    (Binary.certificate q t p hp).2.2.2⟩

#print axioms XG.Binary.Factor.outcomes_eq
#print axioms XG.Binary.Factor.certificate
end
end XG.Binary.Factor
