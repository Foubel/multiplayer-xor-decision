import Witness

/-! Synchronized binary registers turn arbitrary left translations into
involutions. Partial signs vanish off the synchronized subgroup. The
auxiliary choices here prove existence and do not occur in the search. -/
namespace XG.Clock
noncomputable section

variable {k m n : ℕ} (q : Table k m n) (t : Targets m)
variable {G : Type} [Group G] (f : FreeGroup (Fin n) →* G)
variable (hf : ∀ w, (∀ i, f (FreeGroup.map (q i) w) = 1) → score t w = 1)

def sw (x : Fin n) (a : Bool × G) : Bool × G :=
  (!a.1, (if a.1 then (f (FreeGroup.of x))⁻¹ else f (FreeGroup.of x)) * a.2)

@[simp] theorem sw_sw (x : Fin n) (a : Bool × G) : sw f x (sw f x a) = a := by
  rcases a with ⟨b,g⟩
  cases b <;> simp [sw]

abbrev Reg (k : ℕ) (G : Type) := Fin k → Bool × G
abbrev Data (m : ℕ) := Bool × FreeGroup (Fin m)

def pt (a : Data m) : Reg k G := fun i => (a.1, f (FreeGroup.map (q i) a.2))

def step (e : Fin m) (x : Reg k G) : Reg k G := fun i => sw f (q i e) (x i)

def nextW (e : Fin m) (a : Data m) : Data m :=
  (!a.1, (if a.1 then (FreeGroup.of e)⁻¹ else FreeGroup.of e) * a.2)

@[simp] theorem step_step (e : Fin m) (x : Reg k G) :
    step q f e (step q f e x) = x := by funext i; exact sw_sw _ _ _

theorem step_pt (e : Fin m) (a : Data m) :
    step q f e (pt q f a) = pt q f (nextW e a) := by
  funext i
  rcases a with ⟨b,w⟩
  cases b <;> simp [step, sw, pt, nextW]

theorem score_next (e : Fin m) (a : Data m) :
    (score t (nextW e a).2).toAdd = t e + (score t a.2).toAdd := by
  have neg : ∀ x : ZMod 2, -x = x := by decide
  rcases a with ⟨b,w⟩
  cases b <;> simp [score,nextW,neg]

include hf in
theorem same_score {a b : Data m} (h : pt q f a = pt q f b) :
    score t a.2 = score t b.2 := by
  have he := hf (a.2 * b.2⁻¹) (fun i => by
    simp only [map_mul, map_inv, mul_inv_eq_one]
    exact congrArg Prod.snd (congrFun h i))
  rwa [map_mul,map_inv,mul_inv_eq_one] at he

open scoped Classical in
def col (x : Reg k G) : Option (ZMod 2) :=
  if h : x ∈ Set.range (pt q f) then some (score t h.choose.2).toAdd else none

include hf in
theorem col_pt (a : Data m) :
    col q t f (pt q f a) = some (score t a.2).toAdd := by
  have h : pt q f a ∈ Set.range (pt q f) := ⟨a,rfl⟩
  rw [col,dite_eq_left h,same_score q t f hf h.choose_spec]

include hf in
theorem col_step (e : Fin m) (x : Reg k G) :
    col q t f (step q f e x) = (col q t f x).map (fun b => t e + b) := by
  by_cases h : x ∈ Set.range (pt q f)
  · obtain ⟨a,rfl⟩ := h
    rw [step_pt,col_pt _ _ _ hf,col_pt _ _ _ hf,score_next]
    rfl
  · have h' : step q f e x ∉ Set.range (pt q f) := by
      rintro ⟨a,ha⟩
      exact h ⟨nextW e a, by rw [← step_pt, ha, step_step]⟩
    rw [col,dite_eq_right h',col,dite_eq_right h]
    rfl

theorem of_detected (h : Detected q t) : ∃ d, Witness q t d := by
  classical
  obtain ⟨G, g, fin, f, hf⟩ := h
  let _ : Fintype G := Fintype.ofFinite G
  let d := Fintype.card (Bool × G)
  let a : (Bool × G) ≃ Fin d := Fintype.equivFin _
  let s : Switch k n d := fun _ x z => a (sw f x (a.symm z))
  let c : Mark k d := fun x => col q t f (fun i => a.symm (x i))
  refine ⟨d,Fintype.card_pos,s,?_,c,?_,?_⟩
  · intro i x b
    simp [s]
  · let z := pt q f (false,1)
    refine ⟨fun i => a (z i), ?_⟩
    simp only [c,Equiv.symm_apply_apply]
    unfold z; rw [col_pt _ _ _ hf]
    simp
  · intro e x
    simp only [c,s,Equiv.symm_apply_apply]
    exact col_step q t f hf e (fun i => a.symm (x i))

end
end XG.Clock
