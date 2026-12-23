import EffectDef
/-! Transferring a suffix to the other players controls free cancellations
without assuming that measurement effects are projections. -/

namespace XG.Effect.Cancel
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {X : Type}

omit [InnerProductSpace ℂ V] in
theorem tri (a b c : V) : ‖a - c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (a-b) (b-c)

theorem shrink {A : V →L[ℂ] V} (h : Contract A) (a b : V) :
    ‖A a - A b‖ ≤ ‖a-b‖ := by simpa only [map_sub] using h (a-b)

theorem contract_prod {U : X → V →L[ℂ] V} (h : ∀ x, Contract (U x)) (l : List X) :
    Contract ((l.map U).prod) := by
  intro v
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,mul_apply_eq_comp]
    exact (h a _).trans ih

def applyWord (A : X → V →L[ℂ] V) (l : List (X × Bool)) :=
  (l.map (fun a => A a.1)).prod

variable (A : X → V →L[ℂ] V) (v : V) (δ : ℝ)

/-- The mirror operator can be chosen separately for every used letter. -/
def Mirror (x : X) : Prop :=
  ∃ B : V →L[ℂ] V, Contract B ∧ (∀ y, Commute (A y) B) ∧
    ‖A x v - B v‖ ≤ δ ∧ ‖A x (B v) - v‖ ≤ δ

theorem contract_word (h : ∀ x, Contract (A x)) (l : List (X × Bool)) :
    Contract (applyWord A l) := contract_prod (U := fun (a : X × Bool) => A a.1) (fun u => h u.1) l

theorem replace_pair (h : ∀ x, Contract (A x)) (x : X) (hx : Mirror A v δ x)
    (l : List (X × Bool)) (hl : ∀ u ∈ l, Mirror A v δ u.1) :
    ‖A x (A x (applyWord A l v)) - applyWord A l v‖ ≤ 2*((l.length:ℝ)+1)*δ := by
  induction l using List.reverseRec with
  | nil =>
    simp only [applyWord,List.map_nil,List.prod_nil,one_apply_eq_self,
      List.length_nil,Nat.cast_zero,zero_add,mul_one]
    obtain ⟨B,_,_,ha,hb⟩ := hx
    apply (tri _ (A x (B v)) _).trans
    linarith [(shrink (h x) (A x v) (B v)).trans ha]
  | append_singleton l u ih =>
    obtain ⟨B,hB,hc,he,_⟩ := hl u (by simp)
    have h' := ih (fun z hz => hl z (by simp [hz]))
    let P := applyWord A l
    have hc' : Commute P B := by
      apply Commute.list_prod_left
      intro _ hz
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hz
      exact hc z.1
    have e : P (B v) = B (P v) := DFunLike.congr_fun hc'.eq v
    have ax (z) : A x (B z) = B (A x z) := DFunLike.congr_fun (hc x).eq z
    have hstep : ‖P (A u.1 v) - B (P v)‖ ≤ δ := by
      rw [← e]
      exact (shrink (contract_word A h l) _ _).trans he
    have f : applyWord A (l ++ [u]) = P * A u.1 := by simp [P,applyWord]
    rw [f,mul_apply_eq_comp,List.length_append,List.length_singleton,
        Nat.cast_add,Nat.cast_one]
    apply (tri _ (A x (A x (B (P v)))) _).trans
    have g := (shrink (h x) _ _).trans ((shrink (h x) _ _).trans hstep)
    have h₁ : ‖A x (A x (B (P v))) - B (P v)‖ ≤ 2*((l.length:ℝ)+1)*δ := by
      rw [ax,ax]
      exact (shrink hB _ _).trans h'
    have h₂ := tri (A x (A x (B (P v)))) (B (P v)) (P (A u.1 v))
    rw [norm_sub_rev (B (P v))] at h₂
    linarith

theorem one_step (hδ : 0 ≤ δ) (h : ∀ x, Contract (A x)) {l r : List (X × Bool)}
    (hs : FreeGroup.Red.Step l r) (hl : ∀ u ∈ l, Mirror A v δ u.1) :
    ‖applyWord A l v - applyWord A r v‖ ≤ 2*((r.length:ℝ)+1)*δ := by
  cases hs with
  | @not s p x b =>
    have H := replace_pair A v δ h x (hl (x,b) (by simp)) p
      (fun z hz => hl z (by simp [hz]))
    have e : ∀ w, applyWord A (s ++ w) = applyWord A s * applyWord A w :=
      fun w => by simp [applyWord]
    rw [e,e,mul_apply_eq_comp,mul_apply_eq_comp]
    apply (shrink (contract_word A h s) _ _).trans
    have ee : ∀ b l, applyWord A ((x,b)::l) = A x * applyWord A l := fun _ _ => rfl
    rw [ee,ee,mul_apply_eq_comp,mul_apply_eq_comp]
    apply H.trans
    rw [List.length_append,Nat.cast_add]
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem reduces (hδ : 0 ≤ δ) (h : ∀ x, Contract (A x)) {l : List (X × Bool)}
    (hs : FreeGroup.Red l []) (hl : ∀ u ∈ l, Mirror A v δ u.1) :
    ‖applyWord A l v - v‖ ≤ (l.length : ℝ)^2*δ := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => simp [applyWord]
  | @head l r hr _ ih =>
    have hi := ih fun u hu => hl u (hr.sublist.subset hu)
    apply (tri _ (applyWord A r v) _).trans
    apply (add_le_add (one_step A v δ hδ h hr hl) hi).trans
    rw [← hr.length,Nat.cast_add,Nat.cast_ofNat,← add_mul]
    apply mul_le_mul_of_nonneg_right _ hδ
    linarith [Nat.cast_nonneg (α := ℝ) r.length]

theorem exact_reduction [DecidableEq X] (hδ : 0 ≤ δ) (h : ∀ x, Contract (A x))
    (l : List (X × Bool)) (hs : FreeGroup.mk l = 1) (hl : ∀ u ∈ l, Mirror A v δ u.1) :
    ‖applyWord A l v - v‖ ≤ (l.length : ℝ)^2*δ := by
  have he := FreeGroup.reduce.red (L := l)
  rw [FreeGroup.reduce.sound (L₂ := []) hs,FreeGroup.reduce_nil] at he
  exact reduces A v δ hδ h he hl

end
end XG.Effect.Cancel
