import EffectReduce

/-! Reorder complete clauses and split off any one player's reflection
candidate. No relation within a player is imposed. -/
namespace XG.Effect

private theorem product_split {M X : Type} [Monoid M] (a b : X → M)
    (h : ∀ i j, Commute (a i) (b j)) (l : List X) :
    (l.map (fun x => a x * b x)).prod = (l.map a).prod * (l.map b).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons,
      List.map_cons,List.prod_cons]
    refine Commute.mul_mul_mul_comm ?_ _ _
    apply Commute.list_prod_right
    intro _ hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    exact (h j x).symm

namespace POVM
noncomputable section
open Cancel
variable {k m n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (M : POVM k n V)

theorem a_herm (i : Fin k) (x : Fin n) : Herm (M.A i x) := by
  intro u v
  simp only [A,sub_apply,inner_sub_left,inner_sub_right,M.adj i x false u v,M.adj i x true u v]

theorem a_comm (i j : Fin k) (h : i ≠ j) (x y : Fin n) : Commute (M.A i x) (M.A j y) :=
  ((M.cross i j h x y false false).sub_right (M.cross i j h x y false true)).sub_left
    ((M.cross i j h x y true false).sub_right (M.cross i j h x y true true))

theorem a_prod_comm (i : Fin k) (x : Fin n) (y : Fin k → Fin n) (s : List (Fin k))
    (h : i ∉ s) : Commute (M.A i x) (M.prodAt y s) := by
  refine Commute.list_prod_right _ _ ?_
  intro _ hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  exact M.a_comm i j (fun e => h (e ▸ hj)) _ _

def others (x : Fin k → Fin n) (i : Fin k) : V →L[ℂ] V :=
  M.prodAt x ((List.finRange k).erase i)

theorem a_others (x : Fin k → Fin n) (i : Fin k) (z : Fin n) :
    Commute (M.A i z) (M.others x i) :=
  M.a_prod_comm i z x _ (List.nodup_finRange k).not_mem_erase

theorem joint_others (x : Fin k → Fin n) (i : Fin k) :
    M.J x = M.A i (x i) * M.others x i := by
  have hp := List.perm_cons_erase (List.mem_finRange i)
  apply (hp.map (fun j => M.A j (x j))).prod_eq'
  exact List.pairwise_map.mpr ((List.nodup_finRange k).imp fun {a b} h => M.a_comm a b h _ _)

variable (q : Table k m n) (l : List (Fin m × Bool))

def readW (i : Fin k) : List (Fin n × Bool) :=
  l.map (fun u => (q i u.1,u.2))

def localEval (i : Fin k) : V →L[ℂ] V := applyWord (M.A i) (readW q l i)

theorem factor (s : List (Fin k)) (hs : s.Nodup) :
    (l.map (fun a => M.prodAt (fun i => q i a.1) s)).prod =
    (s.map (M.localEval q l)).prod := by
  induction s with
  | nil => simp [prodAt]
  | cons i s ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp hs
    let a (u : Fin m × Bool) := M.A i (q i u.1)
    let b (u : Fin m × Bool) := M.prodAt (fun j => q j u.1) s
    have hc (u z) : Commute (a u) (b z) := M.a_prod_comm _ _ _ _ hn
    rw [List.map_cons,List.prod_cons,← ih hnd]
    change (l.map (fun u => a u * b u)).prod = M.localEval q l i * (l.map b).prod
    rw [product_split a b hc]
    simp [localEval,applyWord,readW,a,Function.comp_def]

end
end POVM
end XG.Effect
