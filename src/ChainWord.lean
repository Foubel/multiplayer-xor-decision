import ChainBar

/-!
Functoriality of the bar in the abelian group and coordinate identities
for the inserted first increment.
-/

namespace XG.Chain.Bar
noncomputable section

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

def act (f : M →ₗ[ℤ] N) (n : ℕ) : Word M n →ₗ[ℤ] Word N n where
  toFun x k := f (x k)
  map_add' x y := by funext k; exact map_add f _ _
  map_smul' c x := by funext k; exact map_smul f _ _

@[simp] lemma act_apply (f : M →ₗ[ℤ] N) (n : ℕ) (x : Word M n) (i : Fin n) :
    act f n x i = f (x i) := rfl

lemma cut_act (f : M →ₗ[ℤ] N) (n i : ℕ) (x : Word M (n+1)) :
    cut n i (act f _ x) = act f _ (cut n i x) := by
  funext k
  simp only [act_apply, cut]
  split_ifs <;> simp [map_add]

lemma ins_act (f : M →ₗ[ℤ] N) (n i : ℕ) (x : Word M n) :
    ins n i (act f _ x) = act f _ (ins n i x) := by
  funext k
  simp only [act_apply, ins]
  split_ifs <;> simp

lemma lead_act (f : M →ₗ[ℤ] N) (n i : ℕ) (x : Word M (n+1)) :
    lead n i (act f _ x) = f (lead n i x) := by
  simp [lead]; split_ifs <;> simp

def map (f : M →ₗ[ℤ] N) : Sim.Map (bar M) (bar N) where
  app := act f
  nat n i _ := cut_act f n i
  deg n i _ := ins_act f n i

def push (a : M) {n : ℕ} (x : Word M n) : Word M (n+1) := Fin.cons a x

omit [AddCommGroup M] in
@[simp] lemma push_zero (a : M) {n : ℕ} (x : Word M n) : push a x 0 = a := rfl
omit [AddCommGroup M] in
@[simp] lemma push_succ (a : M) {n : ℕ} (x : Word M n) (k : Fin n) :
    push a x k.succ = x k := Fin.cons_succ _ _ _

@[simp] lemma cut_push_zero {n : ℕ} (a : M) (x : Word M n) :
    cut n 0 (push a x) = x := by
  funext k
  simp [cut]

@[simp] lemma lead_push {n : ℕ} (a : M) (x : Word M n) : lead n 0 (push a x) = a := rfl

lemma cut_push (n i : ℕ) (a : M) (x : Word M (n+1)) :
    cut (n+1) (i+1) (push a x) = push (a + lead n i x) (cut n i x) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    cases i with
    | zero => simp [cut, lead]; exact push_succ a x 0
    | succ i => simp [cut, lead]
  | succ k =>
    rw [push_succ]
    simp only [cut, Fin.val_succ, Nat.succ_le_succ_iff, Nat.succ_inj,
      push_succ, Fin.castSucc_succ]

lemma ins_zero (n : ℕ) (u : Word M n) : ins n 0 u = push 0 u := by
  funext k
  cases k using Fin.cases with
  | zero => simp [ins]
  | succ k => simp [ins]

lemma push_decompose (n : ℕ) (x : Word M (n+1)) :
    push (x 0) (0 : Word M n) + ins n 0 (cut n 0 x) = x := by
  rw [ins_zero]
  funext k
  cases k using Fin.cases with
  | zero => simp
  | succ k => simp [cut]

def pushMap (M : Type) [AddCommGroup M] (n : ℕ) : M × Word M n →ₗ[ℤ] Word M (n+1) where
  toFun x := push x.1 x.2
  map_add' x y := by
    funext k
    cases k using Fin.cases <;> simp
  map_smul' c x := by
    funext k
    cases k using Fin.cases <;> simp

lemma bar_free [Module.Free ℤ M] : (bar M).IsFree := by
  intro n
  change Module.Free ℤ (Fin n → M)
  induction n with
  | zero => infer_instance
  | succ n ih =>
    exact Module.Free.of_equiv (LinearEquiv.ofBijective (pushMap M n)
      (Fin.consEquiv (fun _ : Fin (n+1) => M)).bijective)

end
end XG.Chain.Bar
