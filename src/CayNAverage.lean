import CayNTable

/-!
Les sommes sont gardées entières. Diviser par n puis réduire modulo les
entiers équivaut à réduire les numérateurs modulo n. Cela donne un
caractère à valeurs dans le groupe cyclique d'ordre n.
-/
namespace XG.Cayley.Nec
noncomputable section

variable {G : Type} [Group G] [Fintype G] (w : FreeGroup (Bool × G))
    (hw : ∀ a : G, FreeGroup.map (questions a) w ∈ delta (FreeGroup G) 3)

def crossSum (i : G) : ℤ := ∑ g, P w i g
def diagSum (b : G) : ℤ := ∑ g, S w g (b*g)

include hw in
theorem average (b i : G) :
    crossSum w (b*i) =
      crossSum w i + diagSum w b + (Fintype.card G : ℤ) * (R w i (b*i) - (v w)^2) := by
  calc
    _ = ∑ g, (P w i (b*g) + S w g (b*g) + (R w i (b*i) - (v w)^2)) := by
      exact Finset.sum_congr rfl fun g _ => by have h := mixed w hw b i g; omega
    _ = _ := by
      have e : ∑ g, P w i (b*g) = crossSum w i := Equiv.sum_comp (Equiv.mulLeft b) _
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,e,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rfl

include hw in
theorem shift (b i : G) :
    (crossSum w (b*i) : ZMod (Fintype.card G)) = crossSum w i + (diagSum w b : ℤ) := by
  rw [average w hw,Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_self,zero_mul,add_zero]

def character : G →* Multiplicative (ZMod (Fintype.card G)) where
  toFun i := Multiplicative.ofAdd ((crossSum w i : ZMod (Fintype.card G)) - crossSum w 1)
  map_one' := by rw [sub_self]; rfl
  map_mul' b i := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul,toAdd_ofAdd]
    have hb := shift w hw b 1
    rw [mul_one] at hb
    rw [shift w hw,hb]
    ring

include hw in
theorem double_diag (b : G) (hb : b ≠ 1) (h₂ : b * b = 1) :
    2 * diagSum w b = (Fintype.card G : ℤ) * (v w)^2 := by
  have he : ∑ g, S w (b*g) (b*(b*g)) = diagSum w b :=
    Equiv.sum_comp (Equiv.mulLeft b) (fun g => S w g (b*g))
  calc
    _ = (∑ g, S w g (b*g)) + ∑ g, S w (b*g) (b*(b*g)) := by rw [he,two_mul]; rfl
    _ = ∑ _g : G, (v w)^2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      rw [← mul_assoc,h₂,one_mul]
      apply S_swap w hw
      intro h
      exact hb (mul_right_cancel (h.symm.trans (one_mul g).symm))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem character_apply (b : G) :
    (character w hw b).toAdd = (diagSum w b : ZMod (Fintype.card G)) := by
  change (crossSum w b : ZMod (Fintype.card G)) - crossSum w 1 = _
  have hb := shift w hw b 1
  rw [mul_one] at hb
  rw [hb,add_sub_cancel_left]

theorem on_involution (hu : sign w ≠ 1) (b : G) (hb : b ≠ 1) (h₂ : b * b = 1) :
    character w hw b ≠ 1 := by
  intro hc
  have hz : (diagSum w b : ZMod (Fintype.card G)) = 0 := by
    rw [← character_apply w hw,hc]
    rfl
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hn : (Fintype.card G : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr Fintype.card_ne_zero
  have he : (v w)^2 = 2*z := by
    apply mul_left_cancel₀ hn
    rw [← double_diag w hw b hb h₂,hz]
    ring
  have odd : ∀ z : ZMod 2, z ≠ 0 → z^2 ≠ 0 := by decide
  apply odd _ (v_ne w hw hu)
  rw [← Int.cast_pow,he,Int.cast_mul,Int.cast_ofNat,show (2 : ZMod 2) = 0 by decide,zero_mul]

#print axioms XG.Cayley.Nec.on_involution
end
end XG.Cayley.Nec
