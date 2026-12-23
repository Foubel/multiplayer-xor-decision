import Words
import DepthAPI
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin

/-!
Les colonnes et les questions désignent ici les générateurs restants,
l'origine ayant été retirée. Une lecture peut envoyer une colonne sur
l'origine, représentée par `none`. L'alphabet dépend du joueur.
-/

namespace XG.Pointed
noncomputable section

abbrev Table (k : ℕ) (E : Type) (B : Fin k → Type) := ∀ i, E → Option (B i)

variable {k : ℕ} {E : Type} {B : Fin k → Type}

def letter {A : Type} : Option A → FreeGroup A
  | none => 1
  | some a => FreeGroup.of a

def read (q : Table k E B) (i : Fin k) : FreeGroup E →* FreeGroup (B i) :=
  FreeGroup.lift fun e => letter (q i e)

@[simp] theorem read_of (q : Table k E B) (i : Fin k) (e : E) :
    read q i (FreeGroup.of e) = letter (q i e) := FreeGroup.lift_apply_of

def exactWord (q : Table k E B) (w : FreeGroup E) : Prop :=
  ∀ i, read q i w = 1

def deepWord (q : Table k E B) (s : ℕ) (w : FreeGroup E) : Prop :=
  ∀ i, XG.deep s (read q i w)

def lattice [DecidableEq E] (P : FreeGroup E → Prop) : Set (E → ℤ) :=
  {z | ∃ w, P w ∧ (exponents E w).toAdd = z}

/-- Forme pointée, avec un même seuil pour toutes les tailles d'alphabets. -/
def Lifts (N : ℕ → ℕ → ℕ) : Prop :=
  (∀ k t, 2 ≤ t → t ≤ N k t) ∧
  ∀ {k : ℕ} {E : Type} {B : Fin k → Type} [Finite E] [∀ i, Finite (B i)]
    (q : Table k E B) (t : ℕ), 2 ≤ t → ∀ w, deepWord q (N k t) w →
      ∃ v, XG.deep t v ∧ ∀ i, read q i v = read q i w

def LatticeEquality (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ {k : ℕ} {E : Type} {B : Fin k → Type} [Finite E] [DecidableEq E] [∀ i, Finite (B i)]
    (q : Table k E B), lattice (exactWord q) = lattice (deepWord q (N k 2))

theorem exact_deep {q : Table k E B} (s : ℕ) {w : FreeGroup E} (h : exactWord q w) :
    deepWord q s w := by
  intro i
  rw [h i, XG.deep, diff_one]
  exact Submodule.zero_mem _

open scoped Pointwise in
theorem deep_map {G H : Type} [Group G] [Group H] {s : ℕ} (f : G →* H)
    {w : G} (h : XG.deep s w) : XG.deep s (f w) := by
  cases s with
  | zero =>
    rw [XG.deep, pow_zero, Submodule.mem_one] at h ⊢
    obtain ⟨z, hz⟩ := h
    exact ⟨z, by rw [← rmap_diff, ← hz, AlgHom.commutes]⟩
  | succ s =>
    exact (delta_deep (Nat.succ_pos _)).mp (delta_map f ((delta_deep (Nat.succ_pos _)).mpr h))

theorem finite_index (A : Type) [Finite A] : ∃ n, Nonempty (A ≃ Fin n) := by
  let := Fintype.ofFinite A
  exact ⟨_, ⟨Fintype.equivFin A⟩⟩

end
end XG.Pointed

