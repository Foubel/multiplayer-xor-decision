import ChainGroup

/-!
The reduced bar construction of an abelian group, in successive
increments. The extra coordinate recording the displacement of the
starting point will be used in both resolutions by fibres.
-/

namespace XG.Chain.Bar
noncomputable section

abbrev Word (M : Type) (n : ℕ) := Fin n → M

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

def cut (n i : ℕ) (x : Word M (n+1)) (k : Fin n) : M :=
  if i ≤ k.val then x k.succ
  else if i = k.val+1 then x k.castSucc + x k.succ
  else x k.castSucc

def ins (n i : ℕ) (x : Word M n) (k : Fin (n+1)) : M :=
  if h : i < k.val then x ⟨k.val-1, by omega⟩
  else if h : k.val < i ∧ k.val < n then x ⟨k.val, h.2⟩
  else 0

def lead (n i : ℕ) (x : Word M (n+1)) : M := if i = 0 then x 0 else 0

def d (M : Type) [AddCommGroup M] (n i : ℕ) : Word M (n+1) →ₗ[ℤ] Word M n where
  toFun := cut n i
  map_add' x y := by
    funext k
    simp only [cut, Pi.add_apply]
    split_ifs <;> abel
  map_smul' c x := by
    funext k
    simp only [cut, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_add]

def s (M : Type) [AddCommGroup M] (n i : ℕ) : Word M n →ₗ[ℤ] Word M (n+1) where
  toFun := ins n i
  map_add' x y := by
    funext k
    simp only [ins, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    funext k
    simp only [ins, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

def headMap (M : Type) [AddCommGroup M] (n i : ℕ) : Word M (n+1) →ₗ[ℤ] M where
  toFun := lead n i
  map_add' x y := by simp [lead]; split_ifs <;> simp
  map_smul' c x := by simp [lead]

lemma dd (n i j : ℕ) (hij : i ≤ j) (_hj : j ≤ n+1) (u : Word M (n+2)) :
    cut n i (cut (n+1) (j+1) u) = cut n j (cut (n+1) i u) := by
  funext k
  simp only [cut, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | rfl | simp [add_assoc]

lemma id0 (n i : ℕ) (_hi : i ≤ n) (u : Word M n) :
    cut n i (ins n i u) = u := by
  funext k
  simp only [cut, ins, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | rfl | simp

lemma id1 (n i : ℕ) (_hi : i ≤ n) (u : Word M n) :
    cut n (i+1) (ins n i u) = u := by
  funext k
  simp only [cut, ins, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | rfl | simp

lemma lt (n i j : ℕ) (hij : i < j) (hj : j ≤ n+1) (u : Word M (n+1)) :
    cut (n+1) i (ins (n+1) j u) = ins n (j-1) (cut n i u) := by
  funext k
  simp only [cut, ins, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | rfl | (apply congrArg u; apply Fin.ext; simp only [Fin.val_succ]; omega)

lemma gt (n i j : ℕ) (hji : j < i) (hi : i ≤ n+1) (u : Word M (n+1)) :
    cut (n+1) (i+1) (ins (n+1) j u) = ins n j (cut n i u) := by
  funext k
  simp only [cut, ins, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | rfl | (apply congrArg u; apply Fin.ext; simp only [Fin.val_succ]; omega) | (congr 1; apply congrArg u; apply Fin.ext; simp only [Fin.val_succ]; omega)

lemma lead_dd (n i j : ℕ) (hij : i ≤ j) (u : Word M (n+2)) :
    lead (n+1) (j+1) u + lead n i (cut (n+1) (j+1) u) =
      lead (n+1) i u + lead n j (cut (n+1) i u) := by
  cases i with
  | zero =>
    cases j with
    | zero => simp [lead, cut]
    | succ j => simp [lead, cut]
  | succ i =>
    have : j ≠ 0 := by omega
    simp [lead, this]

def bar (M : Type) [AddCommGroup M] : Sim where
  X := Word M
  d := d M
  s := s M
  dd := dd
  id0 := id0
  id1 := id1
  lt := lt
  gt := gt


end
end XG.Chain.Bar
