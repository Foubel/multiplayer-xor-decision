import PvmMain

/-! Binary positive operator-valued measurements. We use explicit quadratic
forms and commutation on distinct tensor coordinates/players. -/
namespace XG.Effect
noncomputable section

open scoped InnerProductSpace
variable {k m n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def Herm (A : V →L[ℂ] V) : Prop :=
  ∀ u v, inner ℂ (A u) v = inner ℂ u (A v)
def Pos (A : V →L[ℂ] V) : Prop :=
  ∀ u, 0 ≤ (inner ℂ u (A u)).re
def Contract (A : V →L[ℂ] V) : Prop :=
  ∀ u, ‖A u‖ ≤ ‖u‖

structure POVM (k n : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  ξ : V
  unit : ‖ξ‖ = 1
  P : Fin k → Fin n → Bool → V →L[ℂ] V
  total : ∀ i x u, P i x false u + P i x true u = u
  adj : ∀ i x b, Herm (P i x b)
  pos : ∀ i x b, Pos (P i x b)
  cross : ∀ i j, i ≠ j → ∀ x y b c, Commute (P i x b) (P j y c)

namespace POVM
variable (M : POVM k n V)

def A (i : Fin k) (x : Fin n) : V →L[ℂ] V := M.P i x false - M.P i x true

def prodAt (x : Fin k → Fin n) (l : List (Fin k)) : V →L[ℂ] V :=
  (l.map (fun i => M.A i (x i))).prod

def J (x : Fin k → Fin n) : V →L[ℂ] V := M.prodAt x (List.finRange k)

def project (x : Fin k → Fin n) (a : Fin k → Bool) : V →L[ℂ] V :=
  ((List.finRange k).map (fun i => M.P i (x i) (a i))).prod

def probability (x : Fin k → Fin n) (a : Fin k → Bool) : ℝ :=
  (inner ℂ M.ξ (M.project x a M.ξ)).re

def pass (x : Fin k → Fin n) (z : ZMod 2) : ℝ :=
  ∑ a : Fin k → Bool, if Binary.parity a = z then M.probability x a else 0

def win (q : Table k m n) (t : Targets m) (p : Fin m → ℝ) : ℝ :=
  ∑ e, p e * M.pass (fun i => q i e) (t e)

end POVM

def outcomes (q : Table k m n) (t : Targets m) (p : Fin m → ℝ) : Set ℝ :=
  {z | ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : CompleteSpace V) (M : POVM k n V), M.win q t p = z}

def commutingValue (q : Table k m n) (t : Targets m) (p : Fin m → ℝ) : ℝ :=
  sSup (outcomes q t p)

end
end XG.Effect
