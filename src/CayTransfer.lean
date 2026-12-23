import CayBlock
import Mathlib.GroupTheory.Transfer

/-! Burnside transfer for the prime two and witnesses at every finite depth. -/
namespace XG.Cayley
noncomputable section
open scoped Classical
variable {G P : Type} [Group G] [Group P]

def OddAt (G : Type) [Group G] (n : ℕ) : Prop :=
  ∃ w : FreeGroup (Bool × G), (∀ a, FreeGroup.map (questions a) w ∈ delta (FreeGroup G) n) ∧
    sign w ≠ 1

theorem from_quot [Finite G] [Finite P] (π : G →* P) (ho : ¬2 ∣ Nat.card π.ker)
    (b : G) (hg : ∀ a : G, ∃ t : ℕ, (π b)^t = π a) (n : ℕ) : OddAt G n := by
  let := Fintype.ofFinite π.ker
  rw [Nat.card_eq_fintype_card] at ho
  obtain ⟨w,hi,hw⟩ := symm_word π.ker ho n
  refine ⟨series π w b,fun a => series_deep π hi a ?_,series_odd π hw b⟩
  obtain ⟨t,ht⟩ := hg a
  exact ⟨t % orderOf (π b), Nat.mod_lt _ (orderOf_pos _), (pow_mod_orderOf _ _).trans ht⟩

theorem suffices_transfer [Finite G] (Q : Sylow 2 G) (hc : IsCyclic Q) (n : ℕ) :
    OddAt G n := by
  by_cases he : 2 ∣ Nat.card G
  · have hn := hc.normalizer_le_centralizer ((Nat.minFac_eq_two_iff _).mpr he)
    let π : G →* Q := MonoidHom.transferSylow Q hn
    obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := Q)
    obtain ⟨b,hb⟩ := (Q.isPGroup'.powEquiv' Q.not_dvd_index).surjective g
    have hπ : π b = g := by
      change ((MonoidHom.transferSylow Q hn).domRestrict (Q : Subgroup G)) b = g
      rw [MonoidHom.transferSylow_domRestrict_eq_pow]
      exact hb
    refine from_quot π (MonoidHom.not_dvd_card_ker_transferSylow Q hn) b ?_ n
    intro a
    rw [hπ]
    exact (Submonoid.mem_powers_iff _ _).mp (hg _)
  · have ho : ¬ 2 ∣ Nat.card (1 : G →* G).ker := by
      rw [MonoidHom.ker_one,Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv]
      exact he
    exact from_quot (1 : G →* G) ho 1 (fun _ => ⟨0, by simp⟩) n

#print axioms suffices_transfer
end
end XG.Cayley
