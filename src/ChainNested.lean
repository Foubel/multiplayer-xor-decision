import ChainGroup

/-! Natural inclusions and projections between nested subobjects. -/

namespace XG.Chain.Sim
noncomputable section

structure Part (A : Sim) where
  U : Parts A
  hd : ∀ n i, i ≤ n+1 → ∀ x ∈ U (n+1), A.d n i x ∈ U n
  hs : ∀ n i, i ≤ n → ∀ x ∈ U n, A.s n i x ∈ U (n+1)

namespace Part
variable {A : Sim} (U V : Part A)

def obj := A.sub U.U U.hd U.hs

def inc : Map U.obj A := A.subInc U.U U.hd U.hs

def toL (le : ∀ n, U.U n ≤ V.U n) : Hom U.obj V.obj where
  app n := Submodule.inclusion (M := A.X n) (le n)
  nat n i hi x := by
    apply Subtype.ext
    have e := V.inc.nat n i hi (Submodule.inclusion (le _) x)
    exact e.symm.trans (U.inc.nat n i hi x)

lemma toL_inj (le : ∀ n, U.U n ≤ V.U n) (n : ℕ) :
    Function.Injective ((U.toL V le).app n) := Submodule.inclusion_injective (le n)

lemma exact_of_le (le : ∀ n, U.U n ≤ V.U n) (ge : ∀ n, V.U n ≤ U.U n)
    (n : ℕ) (h : V.obj.ExactAt n) : U.obj.ExactAt n := by
  apply (U.toL V le).of_bijective _ h
  intro i
  exact ⟨U.toL_inj V le i, fun y => ⟨⟨y.val, ge i y.property⟩, rfl⟩⟩

lemma exact_iff (n : ℕ) : U.obj.ExactAt n ↔ A.ExactIn U.U n := by
  constructor
  · intro h x hx hc
    let x' : U.obj.X n := ⟨x, hx⟩
    have hc' : U.obj.Cycle n x' :=
      U.inc.toHom.reflect (fun j => (U.U j).subtype_injective) hc
    obtain ⟨y, hy⟩ := h x' hc'
    exact ⟨y.val, y.property, (U.inc.toHom.bd _ y).trans (congrArg (U.inc.app n) hy)⟩
  · intro h x hx
    obtain ⟨y, hy, he⟩ := h x.val x.property (U.inc.toHom.cycle hx)
    let y' : U.obj.X (n+1) := ⟨y, hy⟩
    exact ⟨y', Subtype.ext ((U.inc.toHom.bd _ y').symm.trans he)⟩

lemma middle {B : Sim} (le : ∀ n, U.U n ≤ V.U n)
    (f : ∀ n, V.U n →ₗ[ℤ] B.X n)
    (nat : ∀ n i (hi : i ≤ n+1) x, B.d n i (f (n+1) x) =
      f n ⟨A.d n i x, V.hd n i hi _ x.property⟩)
    (surj : ∀ n, Function.Surjective (f n))
    (ker : ∀ n (x : V.U n), f n x = 0 ↔ x.val ∈ U.U n)
    {k : ℕ} (hU : U.obj.ExactAt k) (hB : B.ExactAt k) : V.obj.ExactAt k := by
  let p : Hom V.obj B :=
    { app := f
      nat := fun n i hi x => (nat n i hi x).trans
        (congrArg (f n) (Subtype.ext (V.inc.nat n i hi x))) }
  have short : Short (U.toL V le) p := by
    refine ⟨U.toL_inj V le, surj, ?_⟩
    intro n x
    apply (ker n x).trans
    exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
  exact short.middle hU hB

end Part
end
end XG.Chain.Sim
