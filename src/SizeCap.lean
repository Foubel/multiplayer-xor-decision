import SizeDetect
import Bound
import Clock
import CostWidth

/-! The effective dimension estimate uses the number of labelled clauses,
independently of unused symbols and the encoding of their names. -/
namespace XG.Size
open RatPoly

def sizeBits (k m : ℕ) :=
  budget k m (degree k) * (m+1)^(degree k) + 1

def dim (k m : ℕ) := 2 ^ sizeBits k m

theorem dim_eq (k m : ℕ) :
    dim k m = 2 * (2 ^ budget k m (degree k)) ^ ((m+1) ^ degree k) := by
  rw [dim,sizeBits,pow_succ,pow_mul,Nat.mul_comm]

theorem sizeBits_poly (k m : ℕ) :
    sizeBits k m ≤ 9 * (bits k (degree k)+1) * (m+2)^(Compile.power k (degree k) + degree k) + 1 := by
  rw [sizeBits,pow_add, ← Nat.mul_assoc]
  exact Nat.succ_le_succ (Nat.mul_le_mul (Compile.budget_upper _ _ le_rfl)
    (Nat.pow_le_pow_left (by omega) _))

open Primrec

theorem pow_rec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem degree_rec : Primrec degree :=
  nat_sub.comp (Grid.primrec_bound.comp .id (.const 2)) (.const 1)

theorem primrec_sizeBits : Primrec₂ sizeBits := by
  let d : ℕ × ℕ → ℕ := fun a => degree a.1
  have hd : Primrec d := degree_rec.comp fst
  have cd : Primrec (fun a : ℕ × ℕ => colDepth a.1 (d a)) := succ.comp (nat_mul.comp fst hd)
  have bo : Primrec (fun a : ℕ × ℕ => bits a.1 (d a)) :=
    nat_mul.comp (nat_add.comp cd cd) fst
  have bu : Primrec (fun a : ℕ × ℕ => budget a.1 a.2 (d a)) :=
    nat_mul.comp (pow_rec.comp (nat_add.comp (pow_rec.comp (succ.comp snd) cd) (.const 2))
      (.const 2)) (succ.comp bo)
  exact Primrec₂.mk <| succ.comp (nat_mul.comp bu (pow_rec.comp (succ.comp snd) hd))

theorem primrec_dim : Primrec₂ dim :=
  Primrec₂.mk (pow_rec.comp (.const 2) (primrec_sizeBits.comp fst snd))

section
open Clock
variable {k m n : ℕ}

theorem detector_witness (q : Table k m n) (t : Targets m) {G : Type} [Group G] [Finite G]
    (f : FreeGroup (Fin n) →* G)
    (hf : ∀ w, (∀ i, f (FreeGroup.map (q i) w) = 1) → score t w = 1) :
    Witness q t (2 * Nat.card G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, ← Fintype.card_bool, ← Fintype.card_prod]
  let d := Fintype.card (Bool × G)
  let a : (Bool × G) ≃ Fin d := Fintype.equivFin _
  let f' : Switch k n d := fun _ x z => a (sw f x (a.symm z))
  let c : Mark k d := fun x => col q t f (fun i => a.symm (x i))
  refine ⟨Fintype.card_pos,f',?_,c,?_,?_⟩
  · intro i x b
    simp [f']
  · let z := pt q f (false,1)
    refine ⟨fun i => a (z i), ?_⟩
    simp only [c,Equiv.symm_apply_apply]
    unfold z
    rw [col_pt _ _ _ hf]
    simp
  · intro e x
    simp only [c,f',Equiv.symm_apply_apply]
    exact col_step q t f hf e (fun i => a.symm (x i))

end

#print axioms primrec_dim
#print axioms detector_witness
end XG.Size
