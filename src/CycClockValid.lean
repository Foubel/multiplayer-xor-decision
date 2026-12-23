import CycClock

/-! A purely combinatorial converse. The permutations of the witness
detect every signed word with nonzero score. -/
namespace XG.Cyclic

/-- A map whose r-fold iterate is the identity has inverse its
(r-1)-fold iterate, also when r = 1. -/
def periodPerm {α : Type} (r : ℕ) [NeZero r] (f : α → α) (h : ∀ a, f^[r] a = a) :
    Equiv.Perm α :=
  ⟨f, f^[r-1], fun a => by
    rw [← Function.iterate_succ_apply,
      show (r-1).succ = r from Nat.sub_add_cancel (NeZero.pos r), h],
    fun a => by
    rw [← Function.iterate_succ_apply' f (r-1) a,
      show (r-1).succ = r from Nat.sub_add_cancel (NeZero.pos r), h]⟩

variable {k m n r d : ℕ} [NeZero r]

namespace Clock

variable (q : Table k m n) (t : Targets m r)
variable (s : Switch k n d) (hs : Period r s)

/-- One common detector for the k players. Only the i-th component
of the reading of player i is used below. -/
def readings (s : Switch k n d) (hs : Period r s) :
    FreeGroup (Fin n) →* (Fin k → Equiv.Perm (Fin d)) :=
  FreeGroup.lift fun x i => periodPerm r (s i x) (hs i x)

def act (s : Switch k n d) (hs : Period r s) (w : FreeGroup (Fin m))
    (a : Fin k → Fin d) : Fin k → Fin d :=
  fun i => readings s hs (FreeGroup.map (q i) w) i (a i)

theorem act_one (a : Fin k → Fin d) : act q s hs 1 a = a := by
  funext i
  simp [act]

theorem act_mul (u v : FreeGroup (Fin m)) (a : Fin k → Fin d) :
    act q s hs (u*v) a = act q s hs u (act q s hs v a) := by
  funext i
  simp [act]

theorem act_of (e : Fin m) (a : Fin k → Fin d) :
    act q s hs (FreeGroup.of e) a = fun i => s i (q i e) (a i) := by
  funext i
  simp [act, readings, periodPerm]

variable (c : Mark k d r) (hc : Marked q t s c)

include hc in
theorem marked_act (w : FreeGroup (Fin m)) (a : Fin k → Fin d) :
    c (act q s hs w a) = (c a).map (fun b => (score t w).toAdd + b) := by
  induction w using FreeGroup.induction_on generalizing a with
  | one => simp [act_one]
  | of e =>
    rw [act_of, hc.2]
    simp [score]
  | inv_of e ih =>
    have h := ih (act q s hs (FreeGroup.of e)⁻¹ a)
    rw [← act_mul, mul_inv_cancel, act_one] at h
    rw [h, map_inv, toAdd_inv]
    cases c (act q s hs (FreeGroup.of e)⁻¹ a) <;> simp
  | mul u v hu hv =>
    rw [act_mul, hu, hv, map_mul, toAdd_mul]
    cases c a <;> simp [add_assoc]

end Clock

open Clock

theorem witness_detector (q : Table k m n) (t : Targets m r) (h : Witness q t d) :
    ∃ f : FreeGroup (Fin n) →* (Fin k → Equiv.Perm (Fin d)),
      ∀ w, (∀ i, f (FreeGroup.map (q i) w) = 1) → score t w = 1 := by
  obtain ⟨_,s,hs,c,hc⟩ := h
  obtain ⟨a,ha⟩ := hc.1
  refine ⟨readings s hs, fun w hw => ?_⟩
  have he : act q s hs w a = a := by
    funext i
    rw [act, hw i]
    rfl
  have hm := marked_act q t s hs c hc w a
  rw [he] at hm
  cases hca : c a with
  | none => exact (ha hca).elim
  | some b =>
    rw [hca, Option.map_some, Option.some.injEq] at hm
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    exact add_right_cancel (b := b) (by rw [zero_add]; exact hm.symm)

theorem witness_valid (q : Table k m n) (t : Targets m r) (h : Witness q t d) : Valid q t := by
  obtain ⟨f,hf⟩ := witness_detector q t h
  exact fun w hw => hf w fun i => by rw [hw i, map_one]

#print axioms witness_detector
#print axioms witness_valid

end XG.Cyclic
