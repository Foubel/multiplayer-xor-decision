import MagDef
import MagGamma
import Mathlib.Data.Set.Card

/-! Elimination with a positive weight on a free alphabet. At fixed cutoff
it suffices that the alphabet below that cutoff be finite. One elimination
deletes a letter of lowest weight and creates at most one copy of each
other letter at that weight. -/
namespace XG.MW
noncomputable section
open XG.Aug

variable {X G : Type} [Group G] {w : X → ℕ} {a : X} {d N : ℕ}

theorem finite_next (hp : ∀ x, 0 < w x) (a : X)
    (hs : {x | w x < N}.Finite) : {p : Y a | next w a p < N}.Finite := by
  let e : Y a → X × ℕ := fun p => (p.1.val,p.2)
  have he : Function.Injective e := by
    intro x y heq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (congrArg (fun p : X × ℕ => p.2) heq)
  apply ((hs.prod (Set.finite_Iio N)).preimage he.injOn).subset
  intro p h
  change w p.1 + p.2 * w a < N at h
  have hh := Nat.le_mul_of_pos_right p.2 (hp a)
  exact ⟨show w p.1 < N by omega, show p.2 < N by omega⟩

theorem fewer (hp : ∀ x, 0 < w x) (hd : ∀ x, d ≤ w x)
    (hs : {x | w x = d}.Finite) (ha : w a = d) :
    {p : Y a | next w a p = d}.ncard < {x | w x = d}.ncard := by
  let t := {x | w x = d ∧ x ≠ a}
  have st : t ⊂ {x | w x = d} :=
    ⟨fun _ h => h.1,fun e => (e (show a ∈ {x | w x = d} from ha)).2 rfl⟩
  have h (p : Y a) (e : next w a p = d) : w p.1 = d ∧ p.2 = 0 := by
    unfold next at e
    have := hd p.1
    have := Nat.le_mul_of_pos_right p.2 (hp a)
    omega
  apply lt_of_le_of_lt _ (Set.ncard_lt_ncard st hs)
  apply Set.ncard_le_ncard_of_injOn (fun p : Y a => p.1.val) _ _ (hs.subset st.1)
  · exact fun p e => ⟨(h p e).1,p.1.property⟩
  · intro p e q f g
    exact Prod.ext (Subtype.ext g) ((h p e).2.trans (h q f).2.symm)

theorem beta_mem (hp : ∀ x, 0 < w x) (a : X) (f : FreeGroup X →* G)
    (hf : ∀ x, f (FreeGroup.of x) ∈ gamma G (w x)) (y : Y a) :
    (f.comp (beta a)) (FreeGroup.of y) ∈ gamma G (next w a y) := by
  rcases y with ⟨b,n⟩
  simp only [MonoidHom.comp_apply, beta, FreeGroup.lift_apply_of, next]
  induction n with
  | zero => simpa [it] using hf b
  | succ n ih =>
    rw [it,map_mul,map_mul,map_mul,map_inv,map_inv,
        show w b + (n+1)*w a = w a + (w b + n*w a) by rw [Nat.add_mul,one_mul]; omega]
    exact gamma_comm (hp a) (by have := hp b; omega) (hf a) ih

theorem conjugate_W {z : FreeGroup X} (h : W w N (diff z)) (u : FreeGroup X) :
    W w N (diff (u*z*u⁻¹)) := by
  have e : diff (u*z*u⁻¹) = atom u * diff z * atom u⁻¹ := by
    rw [Aug.diff_eq,Aug.diff_eq, mul_sub,mul_one,sub_mul,← atom_mul,← atom_mul,← atom_mul,
        mul_inv_cancel,atom_one]
  rw [e]
  simpa only [zero_add,add_zero] using W.mul (W.mul (W.base (atom u)) h) (W.base (atom u⁻¹))

def Evaluates (w : X → ℕ) (N : ℕ) : Prop :=
  ∀ (G : Type) [Group G] (f : FreeGroup X →* G),
    (∀ x, f (FreeGroup.of x) ∈ gamma G (w x)) →
    ∀ z, W w N (diff z) → f z ∈ gamma G N

theorem eliminate (hr : Rewrite) (ht : Reflects) (hp : ∀ x, 0 < w x) (a : X)
    (ha : w a < N) (ih : Evaluates (next w a) N) : Evaluates w N := by
  intro G g f hf z hz
  obtain ⟨j,v,he⟩ := hr w hp a N ha z hz
  have hc := conjugate_W hz (FreeGroup.of a ^ j)
  rw [he] at hc
  have hev := ih G (f.comp (beta a)) (beta_mem hp a f hf) v (ht w hp a N v hc)
  rw [MonoidHom.comp_apply, ← he,map_mul,map_mul,map_inv] at hev
  have hrot := Subgroup.Normal.mem_comm (inferInstance : (gamma G N).Normal) hev
  simpa only [← mul_assoc,inv_mul_cancel,one_mul] using hrot

def GoodAt (N d : ℕ) : Prop :=
  ∀ (X : Type) (w : X → ℕ), (∀ x, 0 < w x) → (∀ x, d ≤ w x) →
    {x | w x < N}.Finite → Evaluates w N

theorem high (h : N ≤ d) : GoodAt N d := by
  intro X w _ hd _ G g f hf z hz
  clear hz
  induction z using FreeGroup.induction_on with
  | one => exact (map_one f).symm ▸ (gamma G N).one_mem
  | of b => exact gamma_anti (h.trans (hd b)) (hf b)
  | inv_of b hb => rw [map_inv]; exact (gamma G N).inv_mem hb
  | mul x y hx hy => rw [map_mul]; exact (gamma G N).mul_mem hx hy

theorem good_step (hr : Rewrite) (ht : Reflects) (h : d < N)
    (up : GoodAt N (d+1)) : GoodAt N d := by
  intro X w hp hd hs
  generalize he : {x | w x = d}.ncard = r
  induction r using Nat.strong_induction_on generalizing X with
  | h r ih =>
    by_cases hmin : ∃ a : X, w a = d
    · obtain ⟨a,ha⟩ := hmin
      have fs : {x | w x = d}.Finite := hs.subset (fun _ hx => lt_of_eq_of_lt hx h)
      have fl := fewer hp hd fs ha
      rw [he] at fl
      apply eliminate hr ht hp a (ha ▸ h)
      apply ih _ fl _ (next w a) _ _ (finite_next hp a hs) rfl
      · intro p
        exact lt_of_lt_of_le (hp p.1) (Nat.le_add_right _ _)
      · intro p
        exact (hd p.1).trans (Nat.le_add_right _ _)
    · apply up X w hp _ hs
      exact fun x => lt_of_le_of_ne (hd x) fun e => hmin ⟨x,e.symm⟩

theorem weighted (hr : Rewrite) (ht : Reflects) (N : ℕ) : GoodAt N 1 := by
  suffices ∀ b d, N ≤ d+b → GoodAt N d from this N 1 (by omega)
  intro b
  induction b with
  | zero => exact fun _ h => high h
  | succ b ih =>
    intro d hd
    by_cases h : d < N
    · exact good_step hr ht h (ih (d+1) (by omega))
    · exact high (by omega)

end
end XG.MW
