import BoundCone
import BoundBlocks

/-!
Récursivité primitive de la borne exacte de relèvement. Les deux appels
à paramètre variable se ramènent à une récurrence avec compteur décroissant
et à un pli droit sur la liste des dimensions successives.
-/

namespace XG.Grid
namespace Costs

/-- Les paramètres fixes sont la profondeur initiale, l'indice de fin
des incréments et le nombre de couleurs du bloc. -/
def acc (u : ℕ × ℕ × ℕ) : ℕ → ℕ
  | 0 => u.1
  | d+1 => 1 + (u.2.1 - (d+1)) * (acc u d * u.2.2)

theorem acc_ticks {k : ℕ} (M : Finset (Fin k)) (b d ℓ : ℕ) :
    acc (b, d+ℓ, colors M) d = ticks M d ℓ b := by
  induction d generalizing ℓ with
  | zero => rfl
  | succ d ih =>
    rw [acc, ticks, price]
    dsimp only
    rw [Nat.add_sub_cancel_left, show d+1+ℓ = d+(ℓ+1) by omega, ih]

def oneBlock (k : ℕ) (u : ℕ × ℕ) : ℕ :=
  acc (u.2, u.2-1+1, max 1 (k-u.1)) (u.2-1)

theorem oneBlock_eq {k : ℕ} (M : Finset (Fin k)) (b : ℕ) :
    oneBlock k (M.card,b) = blockCost M b :=
  acc_ticks M b (b-1) 1

theorem phase_eq (k r h : ℕ) :
    (bySize k r).foldr (fun a z => oneBlock k (a,z)) (coneQ (r-2) h) = phaseCost k r h := by
  rw [← map_blocks, List.foldr_map, phaseCost]
  simp only [oneBlock_eq]

theorem run_eq (k d h : ℕ) :
    (List.range d).foldr (fun i z => phaseCost k (i+3) z) h = runCost k d h := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ih, runCost]

open Primrec

theorem primrec_acc : Primrec₂ acc := by
  let step (u : ℕ × ℕ × ℕ) (v : ℕ × ℕ) := 1 + (u.2.1 - (v.1+1)) * (v.2 * u.2.2)
  have ps : Primrec₂ step := Primrec₂.mk <|
    nat_add.comp (.const 1) (nat_mul.comp
      (nat_sub.comp (fst.comp (snd.comp fst)) (succ.comp (fst.comp snd)))
      (nat_mul.comp (snd.comp snd) (snd.comp (snd.comp fst))))
  apply (nat_rec fst ps).of_eq
  intro u d
  dsimp only [step]
  induction d with
  | zero => rfl
  | succ d ih =>
    change 1 + (u.2.1 - (d+1)) * (_ * u.2.2) = _
    rw [ih, acc]

theorem primrec_oneBlock : Primrec₂ oneBlock :=
  Primrec₂.mk <| primrec_acc.comp
    (pair (snd.comp snd)
      (pair (succ.comp (nat_sub.comp (snd.comp snd) (.const 1)))
        (nat_max.comp (.const 1) (nat_sub.comp fst (fst.comp snd)))))
    (nat_sub.comp (snd.comp snd) (.const 1))

theorem primrec_phase : Primrec₂ (fun k (u : ℕ × ℕ) => phaseCost k u.1 u.2) := by
  let step (u : ℕ × ℕ × ℕ) (v : ℕ × ℕ) := oneBlock u.1 v
  have ps : Primrec₂ step := primrec_oneBlock.comp₂ (fst.comp₂ .left) .right
  apply Primrec₂.mk
  apply (list_foldr (primrec_bySize.comp fst (fst.comp snd))
    (primrec_coneQ.comp (nat_sub.comp (fst.comp snd) (.const 2)) (snd.comp snd)) ps).of_eq
  exact fun u => phase_eq _ _ _

theorem primrec_run : Primrec₂ (fun k (u : ℕ × ℕ) => runCost k u.1 u.2) := by
  let step (u : ℕ × ℕ × ℕ) (v : ℕ × ℕ) := phaseCost u.1 (v.1+3) v.2
  have ps : Primrec₂ step := Primrec₂.mk <| primrec_phase.comp (fst.comp fst)
    (pair (nat_add.comp (fst.comp snd) (.const 3)) (snd.comp snd))
  apply Primrec₂.mk
  apply (list_foldr (list_range.comp (fst.comp snd)) (snd.comp snd) ps).of_eq
  exact fun u => run_eq _ _ _

end Costs

/-- La borne N(k,t) du théorème est primitive récursive, uniformément
dans le nombre d'axes et la profondeur cible. -/
theorem primrec_bound : Primrec₂ bound :=
  Primrec₂.mk <| Costs.primrec_run.comp Primrec.fst
    (Primrec.pair (Primrec.nat_sub.comp Primrec.fst (.const 2)) Primrec.snd)

end XG.Grid

