import ColorCube

/-! A fixed choice of expressions defines every vertex of the cube. -/
namespace XG.Col.Plan
noncomputable section
open XG.Aug RightDiff
variable {W I G : Type} [Group W] [Group G] [DecidableEq I] {N : I → Subgroup W}
  {J : Finset I} {b H : ℕ} (R : Plan N J (fun _ => b) H)

def term (B : Finset I) (w : W) : Form N :=
  (Form.realize (R.graded B (atom w))).choose

theorem term_lin (B : Finset I) (w : W) : (R.term B w).lin = R.θ B (atom w) :=
  (Form.realize (R.graded B (atom w))).choose_spec.1

theorem term_grade (B : Finset I) (w : W) {i : I} (hi : i ∈ B) :
    (R.term B w).grade i b :=
  (Form.realize (R.graded B (atom w))).choose_spec.2 i hi

def block (Z : Finset I) (w : W) : List (Finset I) → Form N
  | [] => .zero
  | B :: l => .plus (if B ⊆ Z then R.term B w else .zero) (block Z w l)

def corner (Z : Finset I) (w : W) := R.block Z w J.powerset.toList

def partialSum (Z : Finset I) : ZR W →ₗ[ℤ] ZR W :=
  ∑ B ∈ J.powerset, if B ⊆ Z then R.θ B else 0

theorem partial_eval (Z : Finset I) (z : ZR W) :
    R.partialSum Z z = ∑ B ∈ J.powerset, if B ⊆ Z then R.θ B z else 0 := by
  rw [partialSum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro B _
  by_cases e : B ⊆ Z <;> simp [e]

theorem corner_lin (Z : Finset I) (w : W) : (R.corner Z w).lin = R.partialSum Z (atom w) := by
  rw [partial_eval,corner]
  conv_rhs => rw [← Finset.toList_toFinset J.powerset,
    List.sum_toFinset _ J.powerset.nodup_toList]
  generalize J.powerset.toList = l
  induction l with
  | nil => simp [block,Form.lin]
  | cons B l ih =>
    rw [block,Form.lin,ih,List.map_cons,List.sum_cons]
    by_cases h : B ⊆ Z <;> simp [h,term_lin,Form.lin]

theorem corner_top (w : W) : (R.corner J w).lin = atom w := by
  rw [corner_lin,partial_eval]
  refine Eq.trans ?_ (R.total (atom w))
  apply Finset.sum_congr rfl
  intro B hB
  simp [Finset.mem_powerset.mp hB]

theorem partial_kill {Z : Finset I} {i : I} (hi : i ∈ J) (hz : i ∉ Z)
    {z : ZR W} (h : z ∈ Kpow (N i).subtype H) : R.partialSum Z z = 0 := by
  rw [partial_eval]
  apply Finset.sum_eq_zero
  intro B _
  split
  · rename_i hB; exact R.kill i hi B (fun hb => hz (hB hb)) z (Or.inr h)
  · rfl

theorem corner_van {Z : Finset I} {i : I} [hN : (N i).Normal] (hi : i ∈ J)
    (hz : i ∉ Z) (w : W) {S : Type} [Ring S] (f : ZR W →ₗ[ℤ] S) :
    Van H (fun u : N i => f (R.corner Z ((u:W)*w)).lin) := by
  let L : ZR (N i) →ₗ[ℤ] S := f.comp ((R.partialSum Z).comp
    ((LinearMap.mulRight ℤ (atom w)).comp (rmap (N i).subtype).toLinearMap))
  have hk : ∀ t ∈ fil (N i) H, L t = 0 := by
    intro t ht
    have e : rmap (N i).subtype t ∈ Kpow (N i).subtype H := by
      simpa only [one_mul] using kprod (N i).subtype 1 ht
    change f (R.partialSum Z (rmap (N i).subtype t * atom w)) = 0
    rw [R.partial_kill hi hz (Col.kright e _),map_zero]
  have h := van_from_linear L hk
  simpa only [L,LinearMap.comp_apply,LinearMap.mulRight_apply,AlgHom.toLinearMap_apply,
    rmap_atom,Subgroup.coe_subtype,corner_lin,atom_mul] using h

end
end XG.Col.Plan
