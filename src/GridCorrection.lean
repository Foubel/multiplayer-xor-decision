import GridOp
import ConeSemi

/-! Simultaneous corrections on the actual tables, including the full
block and disconnected question projections. -/
namespace XG.Grid
noncomputable section
namespace Multi
open XG.Col SemidirectProduct
variable {k m n : ℕ} (q : Table k m n) {T M : Finset (Fin k)} {X : Type}
  [Nonempty X] (hM : 3 ≤ M.card) (b : ℕ)

theorem operate_raise (hb : 2 ≤ b) (h : T ⊆ M) {ℓ : ℕ} {z : G q X}
    (hz : z ∈ rel q T M X ℓ) (hg : z ∈ delta (G q X) (price M ℓ b))
    (ho : ∀ i, i ∉ M → z ∈ rel q T (insert i M) X (price M ℓ b)) :
    operate q hM b start z⁻¹ * z ∈ rel q T M X (ℓ+1) := by
  obtain ⟨g,hd,rfl⟩ := incl_deep q h hz
  have he (i : Fin k) (hi : i ∈ J hM) :
      inl g⁻¹ ∈ delta (Jet.Extension (color q M i) (Fixed q T M X))
        (1+ℓ*(b*(J hM).card)) := by
    rw [card_J,map_inv]
    apply Subgroup.inv_mem
    refine transfer_depth q h g i (price M ℓ b) hg ?_
    intro e
    exact ho i (by simpa [J,e] using hi)
  have hpos : 1 ≤ b * (J hM).card := Nat.mul_pos (by omega) (J_pos hM)
  have hres := op_raise (plan q hM b) (incl q h X) (translated q h X) (above q h X)
    (fun i _ => color_normal q M i) hpos (Subgroup.inv_mem _ hd) he
  rw [← operate_incl,map_inv,inv_inv] at hres
  exact incl_rel q h hres

def correction (hb : 2 ≤ b) : Correction q M b where
  C := fun t => operate q hM b t
  one := operate_one q hM b
  natural := fun f t _ hz => operate_pull q hM b f t hz
  axes := fun t _ _ V h hz => operate_axes q hM b h t hz V
  weight := fun t _ hz => operate_weight q hM b t hz
  vanish := fun t _ hz => operate_vanish q hM b hb t hz
  protect := fun _ _ _ h _ hPM hz => operate_protect q hM b hb h hPM hz
  raise := fun _ _ _ h _ hz hg ho => operate_raise q hM b hb h hz hg ho

end Multi

theorem corrections {k m n : ℕ} (q : Table k m n) : HasCorrections q :=
  fun _ hM b hb => ⟨Multi.correction q hM b hb⟩

end
end XG.Grid
#print axioms XG.Grid.corrections
