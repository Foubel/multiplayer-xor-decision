import ColorPlan
import Relative

/-! Simultaneous, non-commutative evaluation of labelled differences. -/
namespace XG.Col
noncomputable section
open XG.Aug
variable {W I G H : Type} [Group W] [Group G] [Group H] {N : I → Subgroup W}

namespace Form
variable (r : W → G) (p : Mark N → G)

def eval : Form N → G → G
  | zero, _ => 1
  | unit w, x => r w * x * (r w)⁻¹
  | plus s t, x => eval s x * eval t x
  | neg s, x => (eval s x)⁻¹
  | push v s, x => eval s (bracket (p v) x)

@[simp] theorem eval_one (s : Form N) : eval r p s 1 = 1 := by
  induction s <;> simp [eval, *]

theorem eval_map (f : G →* H) (r' : W → H) (p' : Mark N → H)
    (hr : ∀ w, f (r w) = r' w) (hp : ∀ v, f (p v) = p' v)
    (e : Form N) (x : G) : f (eval r p e x) = eval r' p' e (f x) := by
  induction e generalizing x <;> simp only [eval,bracket,map_one,map_inv,map_mul, *]

theorem eval_mem {A K : Subgroup G} (h : Stable A K) (hr : ∀ w, r w ∈ A)
    (hp : ∀ v, p v ∈ A) (s : Form N) {x : G} (hx : x ∈ K) : eval r p s x ∈ K := by
  induction s generalizing x with
  | zero => exact K.one_mem
  | unit w => exact h (hr w) hx
  | plus s t hs ht => exact K.mul_mem (hs hx) (ht hx)
  | neg s hs => exact K.inv_mem (hs hx)
  | push v s hs => exact hs (K.mul_mem (h (hp v) hx) (K.inv_mem hx))

theorem eval_grade [DecidableEq I] (L : Tower G) (i : I) (hr : ∀ w, r w ∈ L.level 0)
    (hp : ∀ v, p v ∈ L.level 0) (hm : ∀ v, v.i = i → p v ∈ L.level 1)
    (s : Form N) {n : ℕ} (h : s.grade i n) {x : G} {l : ℕ} (hx : x ∈ L.level l) :
    eval r p s x ∈ L.level (l+n) := by
  induction s generalizing n x l with
  | zero => exact Subgroup.one_mem _
  | unit w =>
    have e : n = 0 := h
    subst n
    exact L.stable _ (hr w) hx
  | plus s t hs ht =>
    rw [grade] at h
    exact Subgroup.mul_mem _ (hs h.1 hx) (ht h.2 hx)
  | neg s hs => exact Subgroup.inv_mem _ (hs h hx)
  | push v s hs =>
    rw [grade] at h
    by_cases hv : v.i = i
    · cases n with
      | zero => exact eval_mem _ _ (L.stable _) hr hp _ hx
      | succ n =>
        rw [ite_eq_left hv,Nat.add_sub_cancel] at h
        rw [eval,show l+(n+1)=l+1+n by omega]
        exact hs h (L.raise l (hm _ hv) hx)
    · rw [ite_eq_right hv] at h
      exact hs h (Subgroup.mul_mem _ (L.stable _ (hp v) hx) (Subgroup.inv_mem _ hx))

end Form
end
end XG.Col
