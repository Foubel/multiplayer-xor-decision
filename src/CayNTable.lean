import CayNQuad
import CayDef

/-! Marges et coefficients croisés des lectures de Cayley. Les calculs
s'effectuent dans les libres sur la totalité des alphabets. -/
namespace XG.Cayley.Nec
noncomputable section

open scoped Classical
variable {G : Type} [Group G] (w : FreeGroup (Bool × G))

def R (i j : G) := U w (false,i) (false,j)
def S (g h : G) := U w (true,g) (true,h)
def P (i g : G) := U w (false,i) (true,g)
def v := count w (false,(1:G))

theorem spot_questions (a i g : G) (h : g*a = i) :
    spot i ∘ questions a = spot (false,i) + spot (true,g) := by
  subst i
  funext z
  rcases z with ⟨b,z⟩
  cases b <;> simp [questions,spot]

variable (hw : ∀ a : G, FreeGroup.map (questions a) w ∈ delta (FreeGroup G) 3)

include hw in
theorem margins (i g : G) : count w (false,i) + count w (true,g) = 0 := by
  let a := g⁻¹*i
  have ha : g*a = i := mul_inv_cancel_left g i
  have e := linear_deep (spot i) (delta_anti (by decide : 2 ≤ 3) (hw a))
  rw [linear_map,spot_questions a i g ha,linear_add] at e
  exact e

include hw in
theorem even_count (i : G) : count w (false,i) = v w := by
  exact add_right_cancel ((margins w hw i 1).trans (margins w hw 1 1).symm)

include hw in
theorem odd_count (g : G) : count w (true,g) = -v w :=
  eq_neg_of_add_eq_zero_right (margins w hw 1 g)

include hw in
theorem v_ne (hu : sign w ≠ 1) : (v w : ZMod 2) ≠ 0 := by
  intro h
  apply hu
  apply Multiplicative.toAdd.injective
  rw [sign_exp,← count_eq,odd_count w hw,Int.cast_neg,h,neg_zero]
  rfl

include hw in
theorem S_swap (g h : G) (e : g ≠ h) : S w g h + S w h g = (v w)^2 := by
  have a : (true,g) ≠ (true,h) := fun h => e (congrArg Prod.snd h)
  rw [S,S,U_swap w a,odd_count w hw,odd_count w hw,neg_mul_neg,sq]

include hw in
/-- Équation quadratique du §3, écrite directement avec les deux indices
i et g indépendants. L'identité s'étend à la diagonale grâce à la prise
en compte des termes d'inversion dans quad. -/
theorem mixed (b i g : G) :
    R w i (b*i) + P w i (b*g) - (v w)^2 - P w (b*i) g + S w g (b*g) = 0 := by
  let a := g⁻¹*i
  have ha : g*a = i := mul_inv_cancel_left g i
  have hb : (b*g)*a = b*i := by rw [mul_assoc,ha]
  have e := quad_deep (spot i) (spot (b*i)) (hw a)
  rw [quad_map,spot_questions a i g ha,spot_questions a (b*i) (b*g) hb,
    quad_add_left,quad_add_right,quad_add_right] at e
  have c := U_swap w (show (true,g) ≠ (false,b*i) by simp)
  rw [odd_count w hw,even_count w hw,neg_mul,← sq] at c
  change R w i (b*i) + P w i (b*g) + (U w (true,g) (false,b*i) + S w g (b*g)) = 0 at e
  change U w (true,g) (false,b*i) + P w (b*i) g = - (v w)^2 at c
  omega

#print axioms XG.Cayley.Nec.mixed
end
end XG.Cayley.Nec
