import LiftBookData
import MagGamma

/-! A chain of finite lists certifies a bound in the generated
subgroup. Extraneous codes in a list cannot create a false negative:
its interpretation only uses tuples of actual elements. -/
namespace XG.LiftRun.Book
open scoped commutatorElement

variable {b : RawGroup} {G : Type} [Group G] {σ : G → ℕ} (h : Rep b σ)
  {k t m : ℕ}

def draw (σ : G → ℕ) (x : Fin k → G) : Vec := List.ofFn fun i => σ (x i)

omit [Group G] in
theorem tag_draw (σ : G → ℕ) (x : Fin k → G) (i : Fin k) :
    tag (draw σ x) i.val = σ (x i) := by
  simp [tag,draw,List.getD_eq_getElem?_getD,i.isLt]

include h
theorem draw_inj : Function.Injective (draw (k := k) σ) := by
  intro x y he
  funext i
  apply h.inj
  rw [← tag_draw σ x i,← tag_draw σ y i,he]

theorem draw_one : draw σ (1 : Fin k → G) = constOne b k := by
  simp [draw,constOne,products,h.one]

theorem draw_quot (x y : Fin k → G) :
    draw σ (x / y) = quot b k (draw σ x) (draw σ y) := by
  rw [draw,quot,products,Wire.range_map]
  congr 1
  funext i
  rw [tag_draw,tag_draw,Pi.div_apply,div_eq_mul_inv,h.product,h.inverse]

theorem draw_comm (x y : Fin k → G) :
    draw σ ⁅x,y⁆ = corners b k (draw σ x) (draw σ y) := by
  rw [draw,corners,products,Wire.range_map]
  congr 1
  funext i
  rw [tag_draw,tag_draw,commutatorElement_def]
  simp only [Pi.mul_apply,Pi.inv_apply,h.product,h.inverse,bracket]

def toSub (h : Rep b σ) (l : Layer) (hl : isGroup b k l) : Subgroup (Fin k → G) :=
  let one : draw σ (1 : Fin k → G) ∈ l := by rw [draw_one h]; exact hl.1
  let div : ∀ {x y : Fin k → G}, draw σ x ∈ l → draw σ y ∈ l → draw σ (x/y) ∈ l :=
    fun {x y} hx hy => (draw_quot h x y).symm ▸ hl.2 _ hx _ hy
  let inv : ∀ {x : Fin k → G}, draw σ x ∈ l → draw σ x⁻¹ ∈ l :=
    fun {x} hx => by simpa using div one hx
  { carrier := {x | draw σ x ∈ l}
    one_mem' := one
    inv_mem' := fun hx => inv hx
    mul_mem' := fun {x y} hx hy => by
      change draw σ (x*y) ∈ l
      simpa using div hx (inv hy) }

theorem encloses (c : Chain) (hc : series b k t c) (ht : 0 < t)
    (T : FreeGroup (Fin m) →* (Fin k → G))
    (hT : ∀ i, draw σ (T (FreeGroup.of i)) ∈ line c 0) :
    ∀ j, (hj : j < t) → T.range.lowerCentralSeries j ≤
      toSub h (line c j) (hc.1 _ hj) := by
  let R (j) (hj : j < t) := toSub h (line c j) (hc.1 _ hj)
  have he : T.range ≤ R 0 ht := by
    rintro _ ⟨x,rfl⟩
    induction x using FreeGroup.induction_on with
    | one => rw [map_one]; exact Subgroup.one_mem _
    | of i => exact hT i
    | inv_of i ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
    | mul u v hu hv => rw [map_mul]; exact Subgroup.mul_mem _ hu hv
  intro j hj
  induction j with
  | zero => exact he
  | succ j ih =>
    rw [Subgroup.lowerCentralSeries_succ,Subgroup.commutator_le]
    intro x hx y hy
    change draw σ ⁅x,y⁆ ∈ line c (j+1)
    rw [draw_comm h]
    exact hc.2 j (by omega) _ (ih (by omega) hx) _ (he hy)

theorem includes (c : Chain) (hc : series b k t c) (ht : 0 < t)
    (T : FreeGroup (Fin m) →* (Fin k → G))
    (hT : ∀ i, draw σ (T (FreeGroup.of i)) ∈ line c 0)
    (x : FreeGroup (Fin m)) (hx : x ∈ MW.gamma _ t) :
    draw σ (T x) ∈ line c (t-1) := by
  have H := Subgroup.mem_map_of_mem T hx
  rw [MW.gamma,Subgroup.map_lowerCentralSeries,Subgroup.map_top] at H
  exact encloses h c hc ht T hT (t-1) (by omega) H

#print axioms includes
end XG.LiftRun.Book
