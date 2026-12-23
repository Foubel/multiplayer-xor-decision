import Jet

/-! The depth loss in (2'). Integral finite differences on semidirect
products, for a free kernel of arbitrary rank. -/
namespace XG.Jet
noncomputable section
open XG.Aug RightDiff SemidirectProduct
variable {W C Z : Type} [Group W] [Group Z]

abbrev Extension (N : Subgroup W) (C : Type) :=
  FreeGroup (W × C) ⋊[(Split.shift W C).comp N.subtype] N

theorem on_extension (N : Subgroup W) (P : Subgroup (Extension N C))
    (hl : ∀ w c, inl (FreeGroup.of (w,c)) ∈ P) (hr : ∀ u, inr u ∈ P)
    (x : Extension N C) : x ∈ P := by
  have hx : inl x.left ∈ P := on_free (P.comap inl) (fun y => hl y.1 y.2) _
  simpa only [inl_left_mul_inr_right] using P.mul_mem hx (hr x.right)

variable (N : Subgroup W) (L : W × C → ZR Z) {H : ℕ}

theorem mixed_van (hv : ∀ w c, Van (H+1) (fun u : N => L ((u:W)*w,c)))
    (j : ℕ) :
    Van (j*(H+1)+1) (fun x : Extension N C => series L j x.left) := by
  induction j with
  | zero =>
    rw [zero_mul, Van]
    intro x
    rw [Van]
    funext a
    simp [D,series]
  | succ j ih =>
    refine test_van _ _ (on_extension N _ ?_ ?_)
    · intro w c
      apply good_of_van
      have hh := van_comp (rightHom : Extension N C →* N) (hv w c)
      have hd : D (inl (FreeGroup.of (w,c))) (fun x : Extension N C => series L (j+1) x.left) =
          (fun x : Extension N C => series L j x.left) *
          ((fun u : N => L ((u:W)*w,c)) ∘ (rightHom : Extension N C →* N)) := by
        funext x
        simp only [D,mul_left,left_inl,MonoidHom.comp_apply,Subgroup.coe_subtype,Split.shift_of,
          series_step,add_sub_cancel_left,Pi.mul_apply,Function.comp_apply,rightHom_eq_right]
      rw [hd,Nat.succ_mul,← Nat.add_assoc]
      exact product _ _ ih hh
    · intro u
      apply good_of_van
      have hd : D (inr u) (fun x : Extension N C => series L (j+1) x.left) = 0 := by
        funext x
        simp [D]
      rw [hd]; exact vanZero _

theorem raise (B : FreeGroup (W × C) →* Z)
    (h : ∀ y, diff (B (FreeGroup.of y)) - L y ∈ fil Z 2)
    (hH : 1 ≤ H) (hv : ∀ w c, Van H (fun u : N => L ((u:W)*w,c)))
    {j : ℕ} {g : FreeGroup (W × C)} (hg : g ∈ delta (FreeGroup (W × C)) j)
    (he : inl g ∈ delta (Extension N C) (1+j*H)) :
    B g ∈ delta Z (j+1) := by
  cases H with
  | zero => omega
  | succ H =>
    rw [Nat.add_comm] at he
    have e := van_deep (mixed_van N L hv j) he
    change series L j g = series L j 1 at e
    rw [series_one] at e
    rw [mem_delta,Aug.diff_eq,← e]
    exact approx B L h hg

end
end XG.Jet
#print axioms XG.Jet.raise
