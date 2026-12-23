import CycDef

/-! A cyclic register synchronizes arbitrary group translations. The
correction between successive powers telescopes, including at the wrap
from the last clock position to zero. -/
namespace XG.Cyclic
noncomputable section

variable {k m n r : ℕ}

namespace Clock
variable {G : Type} [Group G]

/-- At position j, move to j+1 and multiply by the ratio of the two
powers. No bound on the order of the group element is required. -/
def sw (g : G) (a : ZMod r × G) : ZMod r × G :=
  (a.1+1, g^(a.1+1).val * ((g^a.1.val)⁻¹ * a.2))

theorem sw_iterate (g : G) (a : ZMod r × G) (l : ℕ) :
    (sw g)^[l] a = (a.1 + (l : ZMod r), g^(a.1 + (l : ZMod r)).val * ((g^a.1.val)⁻¹ * a.2)) := by
  induction l with
  | zero => simp [mul_inv_cancel_left]
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [sw, inv_mul_cancel_left, Nat.cast_succ, add_assoc]

theorem sw_period (g : G) (a : ZMod r × G) : (sw g)^[r] a = a := by
  rw [sw_iterate]
  simp [mul_inv_cancel_left]

abbrev Reg (k r : ℕ) (G : Type) := Fin k → ZMod r × G
abbrev Data (m r : ℕ) := ZMod r × FreeGroup (Fin m)

variable (q : Table k m n) (t : Targets m r)
variable (f : FreeGroup (Fin n) →* G)
variable (hf : ∀ w, (∀ i, f (FreeGroup.map (q i) w) = 1) → score t w = 1)

def pt (a : Data m r) : Reg k r G :=
  fun i => (a.1, f (FreeGroup.map (q i) a.2))

def step (e : Fin m) (x : Reg k r G) : Reg k r G :=
  fun i => sw (f (FreeGroup.of (q i e))) (x i)

theorem step_period (e : Fin m) (x : Reg k r G) : (step q f e)^[r] x = x := by
  funext i
  have he : Function.Semiconj (fun z : Reg k r G => z i)
      (step q f e) (sw (f (FreeGroup.of (q i e)))) := fun _ => rfl
  exact (he.iterate_right r x).trans (sw_period _ _)

theorem step_pt (e : Fin m) (a : Data m r) :
    step q f e (pt q f a) = pt q f (sw (FreeGroup.of e) a) := by
  funext i
  simp [step, pt, sw]

include hf in
theorem same_score {a b : Data m r} (h : pt q f a = pt q f b) :
    score t a.2 = score t b.2 := by
  have he := hf (a.2 * b.2⁻¹) (fun i => by
    simp only [map_mul, map_inv, mul_inv_eq_one]
    exact congrArg Prod.snd (congrFun h i))
  rwa [map_mul, map_inv, mul_inv_eq_one] at he

open scoped Classical in
/-- Only the image of the word registers receives a colour. -/
def col (x : Reg k r G) : Option (ZMod r) :=
  if h : x ∈ Set.range (pt q f) then some (score t h.choose.2).toAdd else none

include hf in
theorem col_pt (a : Data m r) :
    col q t f (pt q f a) = some (score t a.2).toAdd := by
  have h : pt q f a ∈ Set.range (pt q f) := ⟨a,rfl⟩
  rw [col, dite_eq_left h, same_score q t f hf h.choose_spec]

variable [NeZero r]

theorem score_next (e : Fin m) (a : Data m r) :
    (score t (sw (FreeGroup.of e) a).2).toAdd = t e + (score t a.2).toAdd := by
  simp only [sw, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, nsmul_eq_mul,
    ZMod.natCast_zmod_val]
  have he : (score t (FreeGroup.of e)).toAdd = t e := by simp [score]
  rw [he]
  ring

theorem step_mem (e : Fin m) (x : Reg k r G) :
    step q f e x ∈ Set.range (pt q f) ↔ x ∈ Set.range (pt q f) := by
  constructor
  · rintro ⟨a,ha⟩
    have hc : Function.Semiconj (pt (r := r) q f) (sw (FreeGroup.of e)) (step q f e) :=
      fun b => (step_pt q f e b).symm
    refine ⟨(sw (FreeGroup.of e))^[r-1] a, ?_⟩
    rw [hc.iterate_right (r-1) a, ha, ← Function.iterate_succ_apply,
      show (r-1).succ = r from Nat.sub_add_cancel (NeZero.pos r), step_period]
  · rintro ⟨a,rfl⟩
    exact ⟨_, (step_pt q f e a).symm⟩

include hf in
theorem col_step (e : Fin m) (x : Reg k r G) :
    col q t f (step q f e x) = (col q t f x).map (fun b => t e + b) := by
  by_cases h : x ∈ Set.range (pt q f)
  · obtain ⟨a,rfl⟩ := h
    rw [step_pt, col_pt _ _ _ hf, col_pt _ _ _ hf, score_next]
    rfl
  · have h' := mt (step_mem q f e x).mp h
    rw [col, dite_eq_right h', col, dite_eq_right h]
    rfl

end Clock

open Clock

theorem detector_witness [NeZero r] (q : Table k m n) (t : Targets m r)
    {G : Type} [Group G] [Finite G] (f : FreeGroup (Fin n) →* G)
    (hf : ∀ w, (∀ i, f (FreeGroup.map (q i) w) = 1) → score t w = 1) :
    Witness q t (r * Nat.card G) := by
  let _ : Fintype G := Fintype.ofFinite G
  let d := r * Nat.card G
  let a : (ZMod r × G) ≃ Fin d := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, ZMod.card]
    exact congrArg (r * ·) Nat.card_eq_fintype_card.symm)
  let s : Switch k n d := fun _ x z => a (sw (f (FreeGroup.of x)) (a.symm z))
  let c : Mark k d r := fun x => col q t f (fun i => a.symm (x i))
  refine ⟨Nat.mul_pos (NeZero.pos r) Nat.card_pos, s, ?_, c, ?_, ?_⟩
  · intro i x b
    have he : Function.Semiconj a.symm (s i x) (sw (f (FreeGroup.of x))) :=
      fun _ => a.symm_apply_apply _
    exact a.symm.injective ((he.iterate_right r b).trans (sw_period _ _))
  · let z := pt (r := r) q f (0,1)
    refine ⟨fun i => a (z i), ?_⟩
    simp only [c, Equiv.symm_apply_apply]
    unfold z
    rw [col_pt _ _ _ hf]
    simp
  · intro e x
    simp only [c, s, Equiv.symm_apply_apply]
    exact col_step q t f hf e (fun i => a.symm (x i))

#print axioms detector_witness
end
end XG.Cyclic
