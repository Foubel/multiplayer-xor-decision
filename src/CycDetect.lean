import CycMod
import SizeDetect
import SizeCap
import SizeCong
import Mathlib.Data.Nat.Size

/-! A uniform detector at precision r^b. Its local dimension is bounded
solely in terms of k, m and r, without the number of unused questions. -/
namespace XG.Cyclic
open RightDiff Aug RatPoly

variable {k m n r s : ℕ}

theorem shrink (q : Table k m n) (t : Targets m r) (hv : Valid q t) :
    ∃ q' : Table k m m, Valid q' t ∧ ∀ d, Witness q' t d → Witness q t d := by
  let used (i : Fin k) (x : Fin n) : Prop := ∃ e, q i e = x
  have occurs (i : Fin k) (e : Fin m) : used i (q i e) := ⟨e, rfl⟩
  let q' : Table k m m := fun i e => (occurs i e).choose
  have undo (i : Fin k) : q i ∘ q' i = q i :=
    funext fun e => (occurs i e).choose_spec
  refine ⟨q', ?_, ?_⟩
  · intro w hw
    apply hv
    intro i
    have H := congrArg (FreeGroup.map (q i)) (hw i)
    rwa [FreeGroup.map.comp, undo, map_one] at H
  · rintro d ⟨hd, s, hs, c, hc⟩
    classical
    let sw : Switch k n d := fun i x => if h : used i x then s i h.choose else id
    have hr (i : Fin k) (e : Fin m) : sw i (q i e) = s i (q' i e) := by
      unfold sw
      rw [dite_eq_left (occurs i e)]
    refine ⟨hd, sw, ?_, c, hc.1, ?_⟩
    · intro i x a
      unfold sw
      split
      · exact hs _ _ _
      · simp
    · intro e x
      simp only [hr]
      exact hc.2 e x


def dim (k m r : ℕ) := r ^ Size.sizeBits k m

theorem dim_eq (k m r : ℕ) :
    dim k m r = r * (r ^ budget k m (degree k)) ^ ((m+1) ^ degree k) := by
  rw [dim,Size.sizeBits,pow_succ,pow_mul,Nat.mul_comm]

theorem dim_bits (k m r : ℕ) :
    dim k m r ≤ 2 ^ (r.size * (9 * (bits k (degree k)+1) *
      (m+2)^(Compile.power k (degree k) + degree k) + 1)) := by
  exact (Nat.pow_le_pow_left (Nat.lt_size_self r).le _).trans (by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Size.sizeBits_poly k m)))

variable [NeZero r]

theorem detects_at (q : Table k m n) (t : Targets m r) (h : ModTest q t s)
    (w : FreeGroup (Fin m))
    (hw : ∀ i, FreeGroup.map (q i) w ∈ FinDet.cong _ (s+1) (r ^ budget k m s)) :
    score t w = 1 := by
  let b := r ^ budget k m s
  obtain ⟨x,hx⟩ := word_interpolate k s w
  have fit (u : Fin k → Pattern n s) : ∑ j, (x j : ZMod b) *
      (feature q s u ((cols k m s).get j) : ZMod b) = 0 := by
    have H := hx (featurePoly q u) (weaken (featurePoly_van q u))
    simp only [featurePoly_pos, zsmul_eq_mul, Int.cast_id] at H
    have e := congrArg (Int.cast : ℤ → ZMod b) H
    rw [Int.cast_sub,Size.mod_feature q u w hw,sub_self] at e
    simpa only [Int.cast_sum,Int.cast_mul] using e
  have hbit := h (fun j => (x j : ZMod b)) (Size.mod_gram q x fit)
  simp only [LiftMod.residue_val (budget_pos k m s),labels] at hbit
  have he := hx (fun g => (score t g).toAdd) (van_of_le (score_van t)
      (by unfold colDepth; omega))
  simp only [score_rpos,zsmul_eq_mul,map_one,toAdd_one,sub_zero] at he
  rw [hbit] at he
  exact Multiplicative.toAdd.injective he.symm


theorem bounded_detector (q : Table k m m) (t : Targets m r) (hv : Valid q t) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : FreeGroup (Fin m) →* G),
      r * Nat.card G ≤ dim k m r ∧
      ∀ w, (∀ i, f (FreeGroup.map (q i) w) = 1) → score t w = 1 := by
  let s := degree k
  let b := r ^ budget k m s
  have hb : 0 < b := pow_pos (NeZero.pos _) _
  let H := FinDet.cong (FreeGroup (Fin m)) (s+1) b
  let f := QuotientGroup.mk' H
  let : Finite (FreeGroup (Fin m) ⧸ H) := FinDet.finite_cong _ _ hb
  refine ⟨_,inferInstance,inferInstance,f,?_,?_⟩
  · rw [dim_eq]
    exact Nat.mul_le_mul_left _ (Size.card_cong m s b hb)
  intro w hw
  exact detects_at q t ((valid_mod q t).mp hv) w (fun i =>
    (QuotientGroup.eq_one_iff (N := H) _).mp (hw i))

#print axioms dim_bits
#print axioms shrink
#print axioms bounded_detector
end XG.Cyclic
