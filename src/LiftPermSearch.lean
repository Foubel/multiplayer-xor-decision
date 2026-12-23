import LiftBook
import LiftOptimal

/-! Effective search using small permutations, with inexpensive
sufficient and necessary tests prior to the general dovetail. -/
namespace XG.LiftRun.PermSearch
open Wire (erase)
variable {k m n : ℕ} (q : Table k m n) (t : ℕ) (w : Letters m)

theorem negative (ht : 2 ≤ t) :
    (¬ ∃ v, Solves q t w v) ↔ ∃ d, negAt q t w d = true :=
  (no_lift q t w ht).trans (negAt_iff q t w).symm

/-- Test the finite image of degree d after trying a word of length 4d+3. -/
def Stop (j : ℕ) : Prop :=
  (stage (pack q t w) j).isSome = true ∨ (j % 4 = 3 ∧ negAt q t w (j/4) = true)

instance (j : ℕ) : Decidable (Stop q t w j) := by unfold Stop; infer_instance

theorem reaches (ht : 2 ≤ t) : ∃ j, Stop q t w j := by
  by_cases h : ∃ v, Solves q t w v
  · obtain ⟨j,hj⟩ := (has_pack q t w ht).mpr h
    exact ⟨j,.inl hj⟩
  obtain ⟨d,hd⟩ := (negative q t w ht).mp h
  refine ⟨4*d+3,.inr ⟨by omega,?_⟩⟩
  rwa [show (4*d+3)/4 = d by omega]

def side (ht : 2 ≤ t) : Bool :=
  (stage (pack q t w) (Nat.find (reaches q t w ht))).isSome

theorem side_iff (ht : 2 ≤ t) : side q t w ht = true ↔ ∃ v, Solves q t w v := by
  refine ⟨fun h => (has_pack q t w ht).mp ⟨_,h⟩,fun h => ?_⟩
  rcases Nat.find_spec (reaches q t w ht) with hh | ⟨_,hn⟩
  · exact hh
  · exact ((negative q t w ht).mpr ⟨_,hn⟩ h).elim

def possible : Bool :=
  decide (∀ i : Fin k, depth t ((w.map fun z => (q i z.1,z.2)).map erase) = true)

theorem possible_iff (ht : 0 < t) :
    possible q t w = true ↔ deepWord q t (FreeGroup.mk w) := by
  rw [possible,decide_eq_true_eq]
  exact forall_congr' fun i => depth_erase ht (w.map fun z => (q i z.1,z.2))

def member (ht : 2 ≤ t) : Bool :=
  if depth t (w.map erase) then true
  else if ¬ possible q t w = true then false
  else if k ≤ 2 then true
  else if t = 2 then acceptsTwo (pack q 2 w)
  else side q t w ht

theorem member_iff (ht : 2 ≤ t) : member q t w ht = true ↔ ∃ v, Solves q t w v := by
  have hp : 0 < t := by omega
  rw [member]
  split
  · rename_i h
    exact iff_of_true rfl ⟨w,(depth_erase hp w).mp h,fun _ => rfl⟩
  split
  · rename_i h
    exact iff_of_false (by decide)
      (fun ⟨v,hv⟩ => h ((possible_iff q t w hp).mpr (same_readings_deep q t w hp hv)))
  rename_i h
  split
  · rename_i hk
    rw [← checked_small q t w hk ht,checked_isSome,Grid.bound,
      Nat.sub_eq_zero_of_le hk,Grid.runCost]
    exact iff_of_true rfl ⟨ht,(possible_iff q t w hp).mp (not_not.mp h)⟩
  split
  · rename_i h2
    subst t
    exact acceptsTwo_pack q w
  exact side_iff q t w ht

def test (a : Raw) : Bool :=
  if h : OK a then
    member (Wire.table (data a) h.2.1) (target a) (typed a h.2.2) h.1
  else false

theorem test_iff (a : Raw) : test a = true ↔ Has a := by
  rw [test]
  split
  · rename_i h
    rw [member_iff,← has_pack _ _ _ h.1,pack_table a h]
  · rename_i hn
    exact iff_of_false (by decide) (fun h => hn ((has_iff a).mp h).1)

def find := Allowed.extract test fun a => (test_iff a).mp

#print axioms test_iff
end XG.LiftRun.PermSearch
