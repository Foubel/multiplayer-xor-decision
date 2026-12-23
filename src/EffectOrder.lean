import EffectOrderBounds

/-!
Positivité des produits d'effets commutants. La transformation
E ↦ 4(E − E²) conserve les effets. Si B est positif et commute avec E,
une valeur négative de Re ⟪u,E B u⟫ serait amplifiée d'un facteur au
moins quatre à chaque étape, contrairement à Cauchy–Schwarz.
-/
namespace XG.Effect
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

namespace Order

def amplify (E : V →L[ℂ] V) : V →L[ℂ] V :=
  let D := E - E*E
  (D+D) + (D+D)

theorem amplify_apply (E : V →L[ℂ] V) (u : V) :
    amplify E u = ((E u - E (E u)) + (E u - E (E u))) +
      ((E u - E (E u)) + (E u - E (E u))) := rfl

theorem amplify_form (E : V →L[ℂ] V) (u v : V) :
    (inner ℂ u (amplify E v)).re =
      4 * ((inner ℂ u (E v)).re - (inner ℂ u (E (E v))).re) := by
  simp only [amplify_apply, inner_add_right, inner_sub_right,
    Complex.add_re, Complex.sub_re]
  ring

variable {E B : V →L[ℂ] V}

theorem amplify_commute (h : Commute E B) : Commute (amplify E) B := by
  have hd := h.sub_left (h.mul_left h)
  exact (hd.add_left hd).add_left (hd.add_left hd)

theorem UnitEffect.amplify_self (e : UnitEffect E) (u : V) :
    (inner ℂ u (amplify E u)).re = 4 * ((inner ℂ u (E u)).re - ‖E u‖^2) := by
  rw [amplify_form, ← e.adj u (E u), re_self]

theorem UnitEffect.stable (e : UnitEffect E) : UnitEffect (amplify E) := by
  constructor
  · intro u v
    simp only [amplify_apply, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, e.adj u v, e.adj (E u) v, e.adj u (E v)]
  · intro u
    rw [e.amplify_self]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (e.square u))
  · intro u
    rw [e.amplify_self]
    have hv := sq_nonneg ‖signed E u‖
    rw [e.signed_square] at hv
    exact sub_nonneg.mp hv

theorem UnitEffect.step (e : UnitEffect E) (p : Pos B) (h : Commute E B) (u : V) :
    (inner ℂ u (amplify E (B u))).re ≤ 4 * (inner ℂ u (E (B u))).re := by
  have he : E (B u) = B (E u) := DFunLike.congr_fun h.eq u
  rw [amplify_form, ← e.adj u (E (B u)), he]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (p (E u))) (by norm_num)

theorem UnitEffect.iterate (e : UnitEffect E) (p : Pos B) (h : Commute E B)
    (u : V) (n : ℕ) :
    ∃ F, UnitEffect F ∧ Commute F B ∧
      (inner ℂ u (F (B u))).re ≤ 4^n * (inner ℂ u (E (B u))).re := by
  induction n with
  | zero => exact ⟨E, e, h, by simp⟩
  | succ n ih =>
    obtain ⟨F, f, c, r⟩ := ih
    refine ⟨amplify F, f.stable, amplify_commute c, ?_⟩
    rw [pow_succ', mul_assoc]
    exact (f.step p c u).trans (mul_le_mul_of_nonneg_left r (by norm_num))

/-- The factor on the right only needs positivity. -/
theorem UnitEffect.mul_pos (e : UnitEffect E) (p : Pos B) (h : Commute E B) : Pos (E*B) := by
  intro u
  change 0 ≤ (inner ℂ u (E (B u))).re
  by_contra! hn
  have hz : 0 < -(inner ℂ u (E (B u))).re := neg_pos.mpr hn
  obtain ⟨n, r⟩ := pow_unbounded_of_one_lt (‖u‖ * ‖B u‖ / -(inner ℂ u (E (B u))).re)
    (show (1 : ℝ) < 4 by norm_num)
  rw [div_lt_iff₀ hz, mul_neg] at r
  obtain ⟨F, f, _, fr⟩ := e.iterate p h u n
  have hb : -(inner ℂ u (F (B u))).re ≤ ‖u‖ * ‖B u‖ := by
    calc
      _ ≤ |(inner ℂ u (F (B u))).re| := neg_le_abs _
      _ ≤ ‖inner ℂ u (F (B u))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖u‖ * ‖F (B u)‖ := norm_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (f.contract _) (norm_nonneg _)
  exact (not_lt_of_ge ((neg_le_neg fr).trans hb)) r

theorem list_pos {ι : Type} (T : ι → V →L[ℂ] V) (l : List ι)
    (e : ∀ i ∈ l, UnitEffect (T i))
    (h : l.Pairwise (fun i j => Commute (T i) (T j))) : Pos (l.map T).prod := by
  induction l with
  | nil =>
    intro u
    change 0 ≤ (inner ℂ u u).re
    rw [re_self]
    exact sq_nonneg _
  | cons i l ih =>
    obtain ⟨ht,hl⟩ := List.pairwise_cons.mp h
    rw [List.map_cons, List.prod_cons]
    apply (e i List.mem_cons_self).mul_pos (ih (fun j hj => e j (List.mem_cons_of_mem _ hj)) hl)
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact ht j hj

/-- Positive commuting Hermitian contractions have positive finite products. -/
theorem product_pos (l : List (V →L[ℂ] V))
    (e : ∀ E ∈ l, Herm E) (p : ∀ E ∈ l, Pos E) (c : ∀ E ∈ l, Contract E)
    (h : l.Pairwise Commute) : Pos l.prod := by
  simpa only [List.map_id_fun, id_eq] using
    list_pos id l (fun E hE => of_contract (e E hE) (p E hE) (c E hE)) h

end Order

namespace POVM
variable {k n : ℕ} (M : POVM k n V)

theorem project_pos (x : Fin k → Fin n) (a : Fin k → Bool) : Pos (M.project x a) := by
  refine Order.list_pos (fun i => M.P i (x i) (a i)) (List.finRange k)
    (fun i _ => M.unitEffect i (x i) (a i)) ?_
  exact List.Pairwise.imp (fun {i j} hij => M.cross i j hij _ _ _ _) (List.nodup_finRange k)

theorem probability_nonneg (x : Fin k → Fin n) (a : Fin k → Bool) :
    0 ≤ M.probability x a :=
  M.project_pos x a M.ξ

end POVM
end
end XG.Effect
