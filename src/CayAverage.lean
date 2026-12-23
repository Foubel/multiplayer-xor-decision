import CayDef
import Relative
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Symmetrization over an odd-order group. Congruence of an orbit at
one depth gives pairwise commutativity at the next. -/
namespace XG.Cayley
noncomputable section
open scoped Classical
variable {A : Type} [Group A]

abbrev Bit := Multiplicative (ZMod 2)

def tr (a : A) := FreeGroup.map (fun x : A => x * a)

theorem tr_tr (a b : A) (w : FreeGroup A) : tr b (tr a w) = tr (a*b) w := by
  simp only [tr,FreeGroup.map.comp,Function.comp_def,mul_assoc]

def quo (A : Type) [Group A] (n : ℕ) := QuotientGroup.mk' (delta A n)

theorem quo_eq {n : ℕ} {u v : A} : quo A n u = quo A n v ↔ u / v ∈ delta A n :=
  QuotientGroup.eq_iff_div_mem

theorem quo_one {n : ℕ} {u : A} : quo A n u = 1 ↔ u ∈ delta A n :=
  QuotientGroup.eq_one_iff _

theorem quo_respects {B : Type} [Group B] {n : ℕ} {u v : A} (f : A →* B)
    (h : quo A n u = quo A n v) : quo B n (f u) = quo B n (f v) := by
  rw [quo_eq,← map_div]
  exact delta_map f (quo_eq.mp h)

theorem commute_succ {n : ℕ} {u v : A} (h : quo A n u = quo A n v) :
    Commute (quo A (n+1) u) (quo A (n+1) v) := by
  have t := Col.bracket_delta v (quo_eq.mp h)
  have he : Col.bracket v (u / v) = (v*u)/(u*v) := by
    simp only [Col.bracket,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
  rw [he] at t
  have eq := quo_eq.mpr t
  rw [map_mul,map_mul] at eq
  exact eq.symm

def Invariant (n : ℕ) (w : FreeGroup A) : Prop :=
  ∀ a, quo (FreeGroup A) n (tr a w) = quo (FreeGroup A) n w

variable [Fintype A]

def avg (w : FreeGroup A) :=
  ((Finset.univ.toList : List A).map (fun h => tr h w)).prod

theorem avg_invariant {n : ℕ} {w : FreeGroup A} (h : Invariant n w) :
    Invariant (n+1) (avg w) := by
  intro b
  let l := (Finset.univ.toList : List A)
  let π := quo (FreeGroup A) (n+1)
  have dl : l.Nodup := Finset.nodup_toList _
  have ep : (l.map (· * b)).Perm l := by
    refine (List.perm_ext_iff_of_nodup (dl.map (mul_left_injective b)) dl).mpr ?_
    intro x
    have hu : ∀ a : A, a ∈ l := by simp [l]
    exact ⟨fun _ => hu _,fun _ => List.mem_map.mpr ⟨x/b,hu _,div_mul_cancel _ _⟩⟩
  let f := fun a => π (tr a w)
  have hc : ∀ x y, Commute (f x) (f y) :=
    fun x y => commute_succ ((h x).trans (h y).symm)
  have eq := (ep.map f).prod_eq' (List.pairwise_map.mpr (List.pairwise_of_forall hc))
  simpa only [avg,map_list_prod,List.map_map,Function.comp_def,tr_tr,f,l,π] using eq

def OddCounts (w : FreeGroup A) : Prop :=
  ∀ f : FreeGroup A →* Bit, (f w).toAdd = ∑ i, (f (FreeGroup.of i)).toAdd

theorem odd_avg (ho : ¬2 ∣ Fintype.card A) {w : FreeGroup A} (hw : OddCounts w) :
    OddCounts (avg w) := by
  intro f
  have hc : (Fintype.card A : ZMod 2) = 1 := by
    have hn := mt (ZMod.natCast_eq_zero_iff (Fintype.card A) 2).mp ho
    generalize (Fintype.card A : ZMod 2) = d at *
    fin_cases d <;> first | rfl | exact False.elim (hn rfl)
  have e (b : A) : (f (tr b w)).toAdd = (f w).toAdd := by
    change ((f.comp (tr b)) w).toAdd = _
    rw [hw _,hw f]
    simp only [MonoidHom.comp_apply,tr,FreeGroup.map.of]
    exact
      Equiv.sum_comp (Equiv.mulRight b) (fun i => (f (FreeGroup.of i)).toAdd)
  rw [avg,map_list_prod,List.map_map,← List.prod_toFinset _ (Finset.nodup_toList _),
      Finset.toList_toFinset,toAdd_prod]
  simp only [Function.comp_apply,e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,one_mul,hw f]

theorem symm_word (A : Type) [Group A] [Fintype A]
    (ho : ¬2 ∣ Fintype.card A) (n : ℕ) :
    ∃ w : FreeGroup A, Invariant n w ∧ OddCounts w := by
  induction n with
  | zero =>
    refine ⟨((Finset.univ.toList : List A).map FreeGroup.of).prod,?_,?_⟩
    · intro a
      rw [quo_eq,mem_delta,fil_zero]
      exact Submodule.mem_top
    · intro f
      rw [map_list_prod,List.map_map,← List.prod_toFinset _ (Finset.nodup_toList _),
          Finset.toList_toFinset,toAdd_prod]
      rfl
  | succ n ih =>
    obtain ⟨w,hi,hw⟩ := ih
    exact ⟨avg w,avg_invariant hi,odd_avg ho hw⟩

end
end XG.Cayley
