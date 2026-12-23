import Bound

/-! Saturated evaluation of the lifting threshold. For a cap b, each
intermediate slope, tick, block and phase returns at most b. If the
cone already reaches the cap the list of blocks is never generated. -/
namespace XG.LiftRun.Cut
variable (b : ℕ)

theorem clip (f : ℕ → ℕ) (hf : ∀ x, x ≤ f x) (x : ℕ) :
    min b (f (min b x)) = min b (f x) := by
  rcases le_total b x with h | h
  · rw [min_eq_left h,min_eq_left (hf b),min_eq_left (h.trans (hf x))]
  · rw [min_eq_right h]

def slope : ℕ → ℕ
  | 0 => min b 1
  | n+1 => let z := slope n; min b ((n+1)*z*z)

theorem slope_eq (n : ℕ) : slope b n = min b (coneSlope n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [slope,ih,coneSlope]
    refine clip b (fun x => (n+1)*x*x) ?_ _
    intro x
    cases x with
    | zero => exact Nat.zero_le _
    | succ x =>
      exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos x))

def cone (n h : ℕ) : ℕ :=
  if n = 0 then min b h else min b (1+(n+1)*(slope b n * (h-1)))

theorem cone_eq (n h : ℕ) : cone b n h = min b (coneQ n h) := by
  rw [cone,coneQ_affine]
  split
  · rfl
  · rw [slope_eq]
    by_cases h₁ : h-1 = 0
    · simp [h₁]
    refine clip b (fun x => 1+(n+1)*(x*(h-1))) ?_ _
    intro x
    exact (Nat.le_mul_of_pos_right x (Nat.pos_of_ne_zero h₁)).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (Nat.le_add_left _ _))

variable {k : ℕ}

def ticks (M : Finset (Fin k)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => min b x
  | d+1, ℓ, x => min b (Grid.price M ℓ (ticks M d (ℓ+1) x))

theorem ticks_eq (M : Finset (Fin k)) (d : ℕ) {ℓ : ℕ} (h : 1 ≤ ℓ) (x : ℕ) :
    ticks b M d ℓ x = min b (Grid.ticks M d ℓ x) := by
  induction d generalizing ℓ with
  | zero => rfl
  | succ d ih =>
    rw [ticks,ih (Nat.succ_pos _),Grid.ticks]
    exact clip b _ (Grid.price_ge M h) _

def block (M : Finset (Fin k)) (x : ℕ) : ℕ :=
  if b ≤ x then b else ticks b M (x-1) 1 x

theorem block_eq (M : Finset (Fin k)) (x : ℕ) :
    block b M (min b x) = min b (Grid.blockCost M x) := by
  by_cases h : b ≤ x
  · rw [min_eq_left h,block,ite_eq_left le_rfl,min_eq_left (h.trans (Grid.block_ge M x))]
  · rw [min_eq_right (not_le.mp h).le,block,ite_eq_right h,ticks_eq b _ _ le_rfl]
    rfl

theorem fold_eq (l : List (Finset (Fin k))) (x : ℕ) :
    l.foldr (block b) (min b x) = min b (l.foldr Grid.blockCost x) := by
  induction l with
  | nil => rfl
  | cons M l ih => rw [List.foldr_cons,List.foldr_cons,ih,block_eq]

def phase (k r h : ℕ) : ℕ :=
  let z := cone b (r-2) h
  if b ≤ z then b else (Grid.blocks k r).foldr (block b) z

theorem phase_eq (k r h : ℕ) :
    phase b k r h = min b (Grid.phaseCost k r h) := by
  unfold phase Grid.phaseCost
  rw [cone_eq]
  dsimp only
  split
  · rename_i hz
    exact (min_eq_left ((le_trans hz (min_le_right _ _)).trans (Grid.fold_ge _ _))).symm
  · exact fold_eq b _ _

def runCost (k : ℕ) : ℕ → ℕ → ℕ
  | 0, h => min b h
  | d+1, h => if b ≤ h then b else runCost k d (phase b k (d+3) h)

theorem runCost_eq (k d h : ℕ) : runCost b k d h = min b (Grid.runCost k d h) := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    rw [runCost]
    split
    · rename_i he
      exact (min_eq_left (he.trans (Grid.run_ge _ _ _))).symm
    · rw [ih,phase_eq,Grid.runCost]
      exact clip b _ (Grid.run_ge k d) _

def bound (k t : ℕ) := runCost b k (k-2) t

theorem bound_eq (k t : ℕ) : bound b k t = min b (Grid.bound k t) :=
  runCost_eq b k (k-2) t

#print axioms bound_eq
end XG.LiftRun.Cut
