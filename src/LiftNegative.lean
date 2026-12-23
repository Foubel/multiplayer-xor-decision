import LiftNegativePacked

/-! A finite obstruction to lifting, without a depth promise. The same
homomorphism on the question alphabet is applied to every row. At
degree d the search enumerates its generator images in Sym(Fin d).
The converse uses the left regular action of an arbitrary finite group. -/
namespace XG.LiftRun
variable {k m n : ℕ}

namespace Neg
variable {G : Type} [Group G]

def readings (q : Table k m n) (f : FreeGroup (Fin n) →* G) :
    FreeGroup (Fin m) →* (Fin k → G) :=
  MonoidHom.pi fun i => f.comp (FreeGroup.map (q i))

def separates {d : ℕ} (q : Table k m n) (t : ℕ) (w : Letters m)
    (f : FreeGroup (Fin n) →* Equiv.Perm (Fin d)) : Bool :=
  let T := representation.toMonoidHom.comp (readings q f)
  decide (T (FreeGroup.mk w) ∉ lower (generated T) (t-1))

theorem separates_iff {d : ℕ} (q : Table k m n) (t : ℕ)
    (w : Letters m) (f : FreeGroup (Fin n) →* Equiv.Perm (Fin d)) :
    separates q t w f = true ↔
      ∀ v ∈ MW.gamma (FreeGroup (Fin m)) t,
        ¬ (∀ i, f (FreeGroup.map (q i) v) = f (FreeGroup.map (q i) (FreeGroup.mk w))) := by
  simp only [separates,decide_eq_true_eq,image_gamma,not_exists,not_and]
  constructor
  · intro h v hv e
    have eq : readings q f v = readings q f (FreeGroup.mk w) := funext e
    exact h v hv (congrArg representation eq)
  · intro h v hv e
    exact h v hv (congrFun (representation.injective e))

def regular {d : ℕ} (e : G ≃ Fin d) : G →* Equiv.Perm (Fin d) :=
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)

theorem regular_injective {d : ℕ} (e : G ≃ Fin d) : Function.Injective (regular e) := by
  intro x y he
  have h : MulAction.toPermHom G G x = MulAction.toPermHom G G y :=
    e.permCongrHom.injective he
  have h₁ := congrArg (fun p : Equiv.Perm G => p 1) h
  change x * 1 = y * 1 at h₁
  simpa using h₁

theorem already_gamma (t : ℕ) (w : Letters m) (h : depth t (w.map Wire.erase) = true) :
    FreeGroup.mk w ∈ MW.gamma (FreeGroup (Fin m)) t := by
  rw [← MW.magnus_witt,← erase_delta]
  exact (depth_delta _ _).mp h

end Neg

/-- A positive answer certifies that no element of the requested
lower central subgroup has the same readings as the input. -/
def negAt (q : Table k m n) (t : ℕ) (w : Letters m) (d : ℕ) : Bool :=
  if depth t (w.map Wire.erase) then false
  else Neg.assignments n fun p : Fin n → Equiv.Perm (Fin d) =>
    Neg.separates q t w (FreeGroup.lift p)

theorem negAt_spec (q : Table k m n) (t : ℕ) (w : Letters m) (d : ℕ) :
    negAt q t w d = true ↔
      ∃ f : FreeGroup (Fin n) →* Equiv.Perm (Fin d),
        ∀ v ∈ MW.gamma (FreeGroup (Fin m)) t,
          ¬ (∀ i, f (FreeGroup.map (q i) v) = f (FreeGroup.map (q i) (FreeGroup.mk w))) := by
  rw [negAt]
  split
  · rename_i h
    exact ⟨fun h' => (Bool.false_ne_true h').elim,fun ⟨_,hf⟩ =>
      (hf _ (Neg.already_gamma t w h) (fun _ => rfl)).elim⟩
  rw [Neg.assignments_iff]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_,(Neg.separates_iff q t w (FreeGroup.lift p)).mp hp⟩
  · rintro ⟨f,hf⟩
    obtain ⟨p,rfl⟩ := FreeGroup.lift.surjective f
    exact ⟨p,(Neg.separates_iff q t w _).mpr hf⟩

theorem negAt_iff (q : Table k m n) (t : ℕ) (w : Letters m) :
    (∃ d, negAt q t w d = true) ↔
      ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : FreeGroup (Fin n) →* G),
        ∀ v ∈ MW.gamma (FreeGroup (Fin m)) t,
          ¬ (∀ i, f (FreeGroup.map (q i) v) = f (FreeGroup.map (q i) (FreeGroup.mk w))) := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨f,hf⟩ := (negAt_spec q t w d).mp h
    exact ⟨Equiv.Perm (Fin d),inferInstance,inferInstance,f,hf⟩
  · rintro ⟨G,inst,fin,f,hf⟩
    obtain ⟨d,⟨e⟩⟩ := Finite.exists_equiv_fin G
    refine ⟨d,(negAt_spec q t w d).mpr ⟨(Neg.regular e).comp f,?_⟩⟩
    intro v hv he
    exact hf v hv (fun i => Neg.regular_injective e (he i))

#print axioms negAt_spec
#print axioms negAt_iff
end XG.LiftRun
