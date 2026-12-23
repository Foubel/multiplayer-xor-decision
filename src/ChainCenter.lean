import ChainLast
import ChainNested

/-!
Ascending the central layers. The exact sequence of intersections
uses the integral isomorphism (N2), with no choice of lifts in the
simplicial maps. The terminal term is covered by the resolution by
fibres, including the case when it is nonzero.
-/

namespace XG.Chain
noncomputable section
open XG.Aug
open scoped TensorProduct

/-- Augmentation homology bound for a simplicial group. -/
def GS.Bound (S : GS) (c : ℕ) : Prop :=
  ∀ m i, c*i < m → (S.powers m).ExactAt i

lemma GS.Bound.weaken {S : GS} {c d : ℕ} (h : S.Bound c) (hle : c ≤ d) : S.Bound d :=
  fun m i hi => h m i (lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hi)

lemma GS.bound_one (S : GS) : S.Bound 1 ↔ ∀ m, (S.powers m).Vanish m := by
  simp only [GS.Bound, Sim.Vanish, one_mul]

namespace Ext

variable {L : Sim} {Q P : GS} {c : ℕ} (E : Ext L Q P c)

/-- Degreewise freeness of the truncations needed in (N2). -/
def FreeTr (P : GS) : Prop := ∀ n r, 0 < r → Module.Free ℤ (Tr (P.G n) r)

def part (a m : ℕ) : Sim.Part Q.algebra where
  U n := inside (E.j.app n) a m
  hd n i hi _ hx := (E.d_square n i hi).inside_mem hx
  hs n i hi _ hx := (E.s_square n i hi).inside_mem hx

def terminal (a : ℕ) : Sim.Part Q.algebra where
  U n := Kpow (E.j.app n) a
  hd n i hi _ hx := (E.d_square n i hi).k_mem hx
  hs n i hi _ hx := (E.s_square n i hi).k_mem hx

lemma bottom_exact {a m i : ℕ} (hm : m ≤ c*a) (h : (E.term a).ExactAt i) :
    (E.part a m).obj.ExactAt i := by
  apply (E.part a m).exact_of_le (E.terminal a) _ _ _ h
  · intro _ _ hx
    exact hx.1
  · intro n _ hx
    exact ⟨hx, fil_anti hm (kfilter (E.j.app n) (E.depth n).weight a hx)⟩

lemma top_exact {m i : ℕ} (h : (E.part 0 m).obj.ExactAt i) :
    (Q.powers m).ExactAt i := by
  have hh := ((E.part 0 m).exact_iff i).mp h
  intro x hx
  have hx' : x.val ∈ Kpow (E.j.app i) 0 := by rw [kzero]; exact Submodule.mem_top
  obtain ⟨y, hy, he⟩ := hh _ ⟨hx', x.property⟩ ((Q.powerInc m).cycle hx)
  let z : (Q.powers m).X (i+1) := ⟨y, hy.2⟩
  exact ⟨z, Subtype.ext (((Q.powerInc m).bd _ z).symm.trans he)⟩

variable (hf : L.IsFree) (ht : FreeTr P) {r : ℕ}

abbrev pieces (L : Sim) (P : GS) (a r : ℕ) : Sim :=
  (L.mul.graded a).tensor (P.powers r)

def ratio (hf : L.IsFree) (ht : FreeTr P) (a : ℕ) (hr : 0 < r) (n : ℕ) :
    (pieces L P a r).X n ≃ₗ[ℤ] Second (E.j.app n) a (c*a+r) := by
  have hL : Module.Free ℤ (Additive (L.mul.G n)) := hf n
  have := ht n r hr
  exact n2 (E.seq n) (E.depth n) a hr

lemma ratio_nat (a : ℕ) (hr : 0 < r) (n i : ℕ) (hi : i ≤ n+1)
    (x : (pieces L P a r).X (n+1)) :
    (E.d_square n i hi).second a (c*a+r) (E.ratio hf ht a hr (n+1) x) =
      E.ratio hf ht a hr n ((pieces L P a r).d n i x) := by
  have hL : Module.Free ℤ (Additive (L.mul.G n)) := hf n
  have hL' : Module.Free ℤ (Additive (L.mul.G (n+1))) := hf (n+1)
  have := ht n r hr
  have := ht (n+1) r hr
  exact n2_natural (E.seq _) (E.seq _) (E.depth _) (E.depth _) (E.d_square n i hi) a hr x

def get (hf : L.IsFree) (ht : FreeTr P) (a : ℕ) (hr : 0 < r) (n : ℕ) :
    inside (E.j.app n) a (c*a+r) →ₗ[ℤ] (pieces L P a r).X n :=
  (E.ratio hf ht a hr n).symm.toLinearMap.comp (proj _ _)

lemma ratio_get (a : ℕ) (hr : 0 < r) (n : ℕ) (x : inside (E.j.app n) a (c*a+r)) :
    E.ratio hf ht a hr n (E.get hf ht a hr n x) = proj _ _ x :=
  (E.ratio hf ht a hr n).apply_symm_apply _

lemma get_surj (a : ℕ) (hr : 0 < r) (n : ℕ) : Function.Surjective (E.get hf ht a hr n) := by
  intro x
  obtain ⟨y, hy⟩ := proj_surj _ _ (E.ratio hf ht a hr n x)
  exact ⟨y, (E.ratio hf ht a hr n).injective ((E.ratio_get _ _ _ _ _ _).trans hy)⟩

lemma get_ker (a : ℕ) (hr : 0 < r) (n : ℕ) (x : inside (E.j.app n) a (c*a+r)) :
    E.get hf ht a hr n x = 0 ↔ x.val ∈ inside (E.j.app n) (a+1) (c*a+r) := by
  rw [← (E.ratio hf ht a hr n).injective.eq_iff, E.ratio_get, map_zero, proj_zero]

lemma get_nat (a : ℕ) (hr : 0 < r) (n i : ℕ) (hi : i ≤ n+1)
    (x : inside (E.j.app (n+1)) a (c*a+r)) :
    (pieces L P a r).d n i (E.get hf ht a hr (n+1) x) =
      E.get hf ht a hr n ⟨rmap (Q.d n i) x, (E.d_square n i hi).inside_mem x.property⟩ := by
  apply (E.ratio hf ht a hr n).injective
  rw [← E.ratio_nat _ _ _ _ _ _ hi, E.ratio_get, E.ratio_get]
  rfl

include hf ht in
theorem layer_step (a : ℕ) (hr : 0 < r) {i : ℕ}
    (hu : (E.part (a+1) (c*a+r)).obj.ExactAt i)
    (hv : (pieces L P a r).ExactAt i) : (E.part a (c*a+r)).obj.ExactAt i := by
  refine (E.part (a+1) (c*a+r)).middle (E.part a (c*a+r))
    (fun n _ hx => ⟨kanti (E.j.app n) (Nat.le_succ a) hx.1, hx.2⟩)
    (B := pieces L P a r) (E.get hf ht a hr) (E.get_nat hf ht a hr)
    (E.get_surj hf ht a hr) (E.get_ker hf ht a hr) hu hv

include hf in
lemma free_piece (a : ℕ) : (L.mul.graded a).IsFree := by
  intro n
  have hL : Module.Free ℤ (Additive (L.mul.G n)) := hf n
  exact freeT (L.mul.G n) a

/-- Connectivity of the a-th quotient. If the weight of the layer
already exceeds the requested degree the right factor needs no bound. -/
lemma pieces_exact (hf : L.IsFree)
    (hL : ∀ a, (L.mul.powers a).Vanish a) (hP : P.Bound c)
    {a r i : ℕ} (hi : c*i < c*a+r) : (pieces L P a r).ExactAt i := by
  have hG := L.mul.graded_vanish hL a
  by_cases h : i < a
  · exact Sim.tensor_left (free_piece hf a) hG _ i h
  have hp : (P.powers r).Vanish (i-a+1) := by
    intro k hk
    have e := Nat.mul_le_mul_left c (show a+k ≤ i by omega)
    rw [Nat.mul_add] at e
    exact hP r k (by omega)
  exact Sim.tensor_vanish (free_piece hf a) (P.powers_free r) hG hp i (by omega)

include E hf ht in
theorem bound (hc : 0 < c) (hL : ∀ a, (L.mul.powers a).Vanish a)
    (hP : P.Bound c) : Q.Bound c := by
  intro m i hi
  have last (a : ℕ) (ha : m ≤ c*a) : (E.part a m).obj.ExactAt i := by
    have hia : i < a := by
      by_contra hn
      have := Nat.mul_le_mul_left c (show a ≤ i by omega)
      omega
    exact E.bottom_exact ha (E.term_vanish hf a (hL a) i hia)
  have step (a : ℕ) (ha : c*a < m)
      (h : (E.part (a+1) m).obj.ExactAt i) : (E.part a m).obj.ExactAt i := by
    have hr : 0 < m - c*a := by omega
    have hp := pieces_exact hf hL hP (a := a) (r := m-c*a) (i := i) (by omega)
    have hs := E.layer_step hf ht a hr (i := i)
    rw [Nat.add_sub_of_le (Nat.le_of_lt ha)] at hs
    exact hs h hp
  have aux (k a : ℕ) (ha : m ≤ a+k) : (E.part a m).obj.ExactAt i := by
    induction k generalizing a with
    | zero => exact last a (le_trans ha (Nat.le_mul_of_pos_left _ hc))
    | succ k ih =>
      by_cases h : m ≤ c*a
      · exact last a h
      · exact step a (by omega) (ih (a+1) (by omega))
  exact E.top_exact (aux m 0 (by omega))

end Ext
end
end XG.Chain
