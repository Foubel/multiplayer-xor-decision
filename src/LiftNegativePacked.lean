import LiftNegativeSeries
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.TransferInstance

/-! Store each tuple of permutations as two rectangular tables. Products
and inverses thus evaluate entries once, independently of word length.
Assignments of permutations to generators are visited depth first. -/
namespace XG.LiftRun.Neg
variable {k d : ℕ}

abbrev Matrix (k d : ℕ) := Vector (Vector (Fin d) d) k
abbrev Perms (k d : ℕ) := Fin k → Equiv.Perm (Fin d)

def encode (p : Perms k d) : Matrix k d × Matrix k d :=
  (Vector.ofFn fun i => Vector.ofFn (p i),Vector.ofFn fun i => Vector.ofFn (p i).symm)

def Packed (k d : ℕ) := {u : Matrix k d × Matrix k d // ∃ p, encode p = u}

instance : DecidableEq (Packed k d) := by unfold Packed; infer_instance

def packPerm (p : Perms k d) : Packed k d := ⟨encode p,p,rfl⟩

def unpackPerm (u : Packed k d) : Perms k d := fun i =>
  { toFun := fun j => u.val.1[i.val][j.val]
    invFun := fun j => u.val.2[i.val][j.val]
    left_inv := by
      intro j
      obtain ⟨p,hp⟩ := u.property
      dsimp only
      rw [← hp]
      simp [encode]
    right_inv := by
      intro j
      obtain ⟨p,hp⟩ := u.property
      dsimp only
      rw [← hp]
      simp [encode] }

theorem unpack_pack (p : Perms k d) : unpackPerm (packPerm p) = p := by
  funext i
  apply Equiv.Perm.ext
  intro j
  change (encode p).1[i.val][j.val] = _
  simp [encode]

def equiv : Packed k d ≃ Perms k d where
  toFun := unpackPerm
  invFun := packPerm
  right_inv := unpack_pack
  left_inv u := by
    obtain ⟨p,hp⟩ := u.property
    have hu : packPerm p = u := Subtype.ext hp
    rw [← hu,unpack_pack]

instance : Group (Packed k d) := equiv.group
instance : Finite (Packed k d) := equiv.finite_iff.mpr inferInstance

def representation : Perms k d ≃* Packed k d := equiv.mulEquiv.symm

def assignments {A : Type} [Fintype A] : (n : ℕ) → ((Fin n → A) → Bool) → Bool
  | 0, f => f Fin.elim0
  | n+1, f => decide (∃ x : A, assignments n (fun p => f (Fin.cons x p)) = true)

theorem assignments_iff {A : Type} [Fintype A] (n : ℕ) (f : (Fin n → A) → Bool) :
    assignments n f = true ↔ ∃ p, f p = true := by
  induction n with
  | zero =>
    rw [assignments]
    exact ⟨fun h => ⟨_,h⟩,fun ⟨p,h⟩ => (Subsingleton.elim p Fin.elim0) ▸ h⟩
  | succ n ih =>
    simp only [assignments,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨x,p,h⟩
      exact ⟨_,h⟩
    · rintro ⟨p,h⟩
      exact ⟨p 0,Fin.tail p,by rwa [Fin.cons_self_tail]⟩

end XG.LiftRun.Neg
