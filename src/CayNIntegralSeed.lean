import CayNIntegralReverse
import CayNTable

/-! Construction d'une relation de profondeur trois dont les marges sont
deux fois le vecteur primitif. Aucune condition sur les Sylow. -/
namespace XG.Cayley.Integral
noncomputable section

open scoped Classical
variable {H : Type} [Group H] {E X : Type}

theorem diff_prod (l : List H) :
    diff l.prod - (l.map diff).sum ∈ fil H 2 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons,List.map_cons,List.sum_cons]
    have h := Submodule.add_mem _ (diff_product x l.prod) ih
    convert h using 1
    abel

theorem diff_bundle [Fintype X] (g : X → H) :
    diff ((Finset.univ.toList.map g).prod) - (∑ x, diff (g x)) ∈ fil H 2 := by
  have h := diff_prod (Finset.univ.toList.map g)
  rw [List.map_map,Finset.sum_map_toList] at h
  exact h

theorem linear_prod (f : E → ℤ) (g : X → E) (l : List X) :
    Nec.linear f (l.map (fun x => FreeGroup.of (g x))).prod =
      (l.map (fun x => f (g x))).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.sum_cons,Nec.linear_mul,
      Nec.linear_of,ih]

variable {G : Type} [Group G] [Fintype G]

def bundle (G : Type) [Fintype G] (b : Bool) : FreeGroup (Bool × G) :=
  (Finset.univ.toList.map (fun g : G => FreeGroup.of (b,g))).prod

def seed (G : Type) [Fintype G] : FreeGroup (Bool × G) :=
  bundle G false * (bundle G true)⁻¹

omit [Group G] in
theorem count_bundle (b d : Bool) (i : G) :
    Nec.count (bundle G b) (d,i) = if d = b then 1 else 0 := by
  rw [Nec.count,bundle,linear_prod _ (fun g => (b,g)),Finset.sum_map_toList]
  by_cases h : d = b
  · subst d
    simp [Nec.spot]
  · simp [Nec.spot,h]

theorem v_seed (G : Type) [Group G] [Fintype G] : Nec.v (seed G) = 1 := by
  have inv (w : FreeGroup (Bool × G)) :
      Nec.count w⁻¹ (false,(1:G)) = -Nec.count w (false,(1:G)) := by
    simp [Nec.count,Nec.linear]
  rw [Nec.v,seed,Nec.count,Nec.linear_mul]
  change Nec.count _ (false,(1:G)) + Nec.count _ (false,(1:G)) = 1
  rw [inv,count_bundle,count_bundle]
  simp

theorem seed_deep (a : G) :
    FreeGroup.map (questions a) (seed G) ∈ delta (FreeGroup G) 2 := by
  have e : (∑ g : G, diff (FreeGroup.of (g*a))) = ∑ g : G, diff (FreeGroup.of g) :=
    Equiv.sum_comp (Equiv.mulRight a) (fun g => diff (FreeGroup.of g))
  have l := diff_bundle (fun g : G => FreeGroup.of g)
  have r := diff_bundle (fun g : G => FreeGroup.of (g*a))
  rw [e] at r
  have h := Submodule.sub_mem _ l r
  rw [sub_sub_sub_cancel_right] at h
  rw [seed,map_mul,map_inv]
  apply delta_pair
  simp only [bundle,map_list_prod,List.map_map,Function.comp_def]
  exact h

theorem doubled_seed (a : G) :
    FreeGroup.map (questions a) (doubled (seed G)) ∈ delta (FreeGroup G) 3 := by
  rw [map_doubled]
  exact doubled_deep _ (seed_deep a)

theorem v_doubled (G : Type) [Group G] [Fintype G] :
    Nec.v (doubled (seed G)) = 2 := by
  change Nec.linear _ (doubled (seed G)) = 2
  rw [linear_doubled]
  change 2 * Nec.v (seed G) = 2
  rw [v_seed,mul_one]

#print axioms XG.Cayley.Integral.doubled_seed
end
end XG.Cayley.Integral
