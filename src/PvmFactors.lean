import PvmCoord

/-!
Les matrices locales sont de véritables projecteurs orthogonaux.
La condition Local équivaut exactement à leur existence lorsque les
dimensions locales sont toutes égales et strictement positives.
-/
namespace XG.Binary.Factor
noncomputable section

structure Measurement (d : ℕ) where
  P : Bool → Mat d
  total : P false + P true = 1
  idem : ∀ b, P b * P b = P b
  adj : ∀ b, (P b).conjTranspose = P b

structure Strategy (k n : ℕ) (d : Fin k → ℕ) where
  ξ : Hilbert d
  unit : ‖ξ‖ = 1
  measure : ∀ (i : Fin k), Fin n → Measurement (d i)

variable {k m n D : ℕ} {d : Fin k → ℕ}

namespace Measurement
variable {i : Fin k} (M : Measurement (d i))

theorem act_total (u : Hilbert d) :
    act i (M.P false) u + act i (M.P true) u = u := by
  rw [← act_add,M.total,act_one]

theorem act_idem (b : Bool) (u : Hilbert d) :
    act i (M.P b) (act i (M.P b) u) = act i (M.P b) u := by
  rw [← act_mul,M.idem]

theorem act_orth (u v : Hilbert d) :
    inner ℂ (act i (M.P false) u) (act i (M.P true) v) = 0 := by
  have h := M.act_total (act i (M.P true) v)
  rw [M.act_idem] at h
  have H := add_right_cancel (h.trans (zero_add _).symm)
  rw [act_adjoint, M.adj, H, inner_zero_right]

end Measurement

def Strategy.toPVM (M : Strategy k n d) : PVM k n (Hilbert d) where
  ξ := M.ξ
  unit := M.unit
  P i x b := act i ((M.measure i x).P b)
  total i x := (M.measure i x).act_total
  idem i x := (M.measure i x).act_idem
  orth i x := (M.measure i x).act_orth
  cross _ _ h _ _ _ _ := act_swap h _ _

theorem Strategy.local (M : Strategy k n (fun _ => D)) : Local M.toPVM := by
  intro i x b
  exact ⟨(M.measure i x).P b, act_apply i _⟩

private theorem measurement_of_local {V : PVM k n (Space k D)} (h : Local V)
    (hd : 0 < D) (i : Fin k) (x : Fin n) :
    ∃ B : Measurement D, ∀ b : Bool, act (d := fun _ => D) i (B.P b) = V.P i x b := by
  let d : Fin k → ℕ := fun _ => D
  let A (b : Bool) : Mat D := Matrix.of (h i x b).choose
  have np : Nonempty (Idx d) := ⟨fun _ => ⟨0,hd⟩⟩
  have inj := act_injective i np
  have eq (b : Bool) : act (d := d) i (A b) = V.P i x b := by
    apply ContinuousLinearMap.ext
    intro v
    ext a
    exact ((h i x b).choose_spec v a).symm
  refine ⟨⟨A,?_,?_,?_⟩,eq⟩
  · apply inj
    apply ContinuousLinearMap.ext
    intro v
    rw [act_add,eq,eq,V.total,act_one]
  · intro b
    apply inj
    apply ContinuousLinearMap.ext
    intro v
    rw [act_mul,eq,V.idem]
  · intro b
    apply inj
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [← act_adjoint,eq,V.adjoint]

theorem local_iff {M : PVM k n (Space k D)} (hd : 0 < D) :
    Local M ↔ ∃ S : Strategy k n (fun _ => D), S.toPVM = M := by
  constructor
  · intro h
    let B (i : Fin k) (x : Fin n) := (measurement_of_local h hd i x).choose
    refine ⟨⟨M.ξ,M.unit,B⟩,PVM.ext rfl ?_⟩
    funext i x b
    exact (measurement_of_local h hd i x).choose_spec b
  · rintro ⟨S,rfl⟩
    exact S.local

end
#print axioms XG.Binary.Factor.local_iff
end XG.Binary.Factor
