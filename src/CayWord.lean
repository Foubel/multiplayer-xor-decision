import CayWordUniversal

/-!
Les signes d'un mot libre sont sans effet sur la parité du nombre de
clauses O₁. Un représentant signé dont toutes les lectures sont triviales
donne une vraie réfutation en oubliant ses signes. En sens inverse, on
réattribue les signes alternés directement à la liste de clauses.
-/
namespace XG.Cayley
noncomputable section
open scoped Classical

variable {G : Type} [Group G]

/-- Réfutation par une liste de clauses, répétitions autorisées.
Chaque joueur peut effacer successivement deux questions voisines égales. -/
def TrueRefutation (G : Type) [Group G] : Prop :=
  ∃ l : List (Bool × G), Even l.length ∧ Odd (l.count (true,1)) ∧
    ∀ a : G, Cancels (l.map (questions a))

theorem true_iff_universal :
    TrueRefutation G ↔ ∃ l : List (Bool × G), Even l.length ∧ Odd (l.count (true,1)) ∧
      ∀ a : G, InvolutionIdentity (l.map (questions a)) := by
  simp only [TrueRefutation, cancels_iff_identity]

namespace Word

theorem sign_marked (s : Bool) (z : Bool × G) :
    (sign (marked s z)).toAdd = target z := by
  have hn : ∀ a : ZMod 2, -a = a := by decide
  cases s <;> simp [marked, hn]

theorem sign_count (l : List ((Bool × G) × Bool)) :
    (sign (FreeGroup.mk l)).toAdd = ((l.map Prod.fst).count (true,1) : ZMod 2) := by
  induction l with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one]
    rfl
  | cons p l ih =>
    obtain ⟨z,s⟩ := p
    rw [mk_cons, map_mul, toAdd_mul, sign_marked, ih, List.map_cons, List.count_cons]
    by_cases hz : z = (true,1) <;> simp [target, hz, add_comm]

theorem sign_ne_iff (l : List ((Bool × G) × Bool)) :
    sign (FreeGroup.mk l) ≠ 1 ↔ Odd ((l.map Prod.fst).count (true,1)) := by
  rw [← Multiplicative.toAdd.injective.ne_iff, sign_count, toAdd_one,
    ← Nat.not_even_iff_odd, even_iff_two_dvd, ne_eq, ZMod.natCast_eq_zero_iff]

theorem alt_sign_ne_iff (s : Bool) (l : List (Bool × G)) :
    sign (alternating s l) ≠ 1 ↔ Odd (l.count (true,1)) := by
  rw [alternating, sign_ne_iff, forget_orient]

theorem forget_map {l : List ((Bool × G) × Bool)} (a : G)
    (h : FreeGroup.map (questions a) (FreeGroup.mk l) = 1) :
    Cancels ((l.map Prod.fst).map (questions a)) := by
  rw [FreeGroup.map.mk] at h
  simpa only [List.map_map, Function.comp_def] using forget_one h

theorem erase_signs (l : List ((Bool × G) × Bool))
    (h : ∀ a, FreeGroup.map (questions a) (FreeGroup.mk l) = 1)
    (hs : sign (FreeGroup.mk l) ≠ 1) :
    Even (l.map Prod.fst).length ∧ Odd ((l.map Prod.fst).count (true,1)) ∧
      ∀ a : G, Cancels ((l.map Prod.fst).map (questions a)) := by
  have all := fun a => forget_map a (h a)
  exact ⟨by simpa only [List.length_map] using (all 1).even, (sign_ne_iff _).mp hs, all⟩

/-- For a prescribed list of clauses, a working choice of signs exists
exactly when the alternating choice works. The unsigned list is unchanged. -/
theorem signed_iff (l : List (Bool × G)) :
    (Even l.length ∧ Odd (l.count (true,1)) ∧ ∀ a : G, Cancels (l.map (questions a))) ↔
      ∃ s : List ((Bool × G) × Bool), s.map Prod.fst = l ∧
        (∀ a, FreeGroup.map (questions a) (FreeGroup.mk s) = 1) ∧ sign (FreeGroup.mk s) ≠ 1 := by
  constructor
  · rintro ⟨_, odd, hl⟩
    refine ⟨orient true l, forget_orient true l, ?_, (alt_sign_ne_iff true l).mpr odd⟩
    intro a
    change FreeGroup.map (questions a) (alternating true l) = 1
    rw [alt_map, alt_one_iff]
    exact hl a
  · rintro ⟨s,rfl,hs,odd⟩
    exact erase_signs s hs odd

end Word

theorem true_iff :
    TrueRefutation G ↔ ∃ w : FreeGroup (Bool × G),
      (∀ a, FreeGroup.map (questions a) w = 1) ∧ sign w ≠ 1 := by
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨s,_,h,hs⟩ := (Word.signed_iff l).mp hl
    exact ⟨FreeGroup.mk s,h,hs⟩
  · rintro ⟨⟨l⟩,h,hs⟩
    exact ⟨l.map Prod.fst, Word.erase_signs l h hs⟩

end
end XG.Cayley
