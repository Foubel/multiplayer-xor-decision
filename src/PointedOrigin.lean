import PointedTransfer

/-!
Libre réduit d'un ensemble pointé. La colonne d'origine o et sa lecture
chez chaque joueur représentent l'élément neutre.
-/

namespace XG.Pointed
noncomputable section

abbrev Away {A : Type} (o : A) := {x : A // x ≠ o}

variable {A : Type}

open Classical in
def omitOrigin (o x : A) : Option (Away o) :=
  if h : x = o then none else some ⟨x, h⟩

@[simp] theorem omitOrigin_self (o : A) : omitOrigin o o = none := by
  simp [omitOrigin]

@[simp] theorem omitOrigin_coe (o : A) (x : Away o) : omitOrigin o x.val = some x := by
  simp [omitOrigin, x.property]

def gen (o x : A) := letter (omitOrigin o x)

@[simp] theorem gen_self (o : A) : gen o o = 1 := by simp [gen, letter]

@[simp] theorem gen_coe (o : A) (x : Away o) : gen o x.val = FreeGroup.of x := by
  simp [gen, letter]

variable {k : ℕ} {E : Type} {B : Fin k → Type} (o : E) (p : ∀ i, E → B i)

/-- La réduction pointe chaque alphabet en l'image de l'origine. -/
def reduced : Table k (Away o) (fun i => Away (p i o)) :=
  fun i e => omitOrigin (p i o) (p i e)

def readAt (i : Fin k) : FreeGroup (Away o) →* FreeGroup (Away (p i o)) :=
  read (reduced o p) i

/-- La formule de lecture vaut aussi lorsque la colonne, ou sa question,
est à l'origine. -/
theorem readAt_gen (i : Fin k) (x : E) :
    readAt o p i (gen o x) = gen (p i o) (p i x) := by
  by_cases h : x = o
  · subst x
    simp
  · let e : Away o := ⟨x, h⟩
    rw [show gen o x = FreeGroup.of e from gen_coe o e, readAt, read_of]
    rfl

theorem readAt_unique (i : Fin k)
    (f : FreeGroup (Away o) →* FreeGroup (Away (p i o)))
    (hf : ∀ x, f (gen o x) = gen (p i o) (p i x)) :
    f = readAt o p i := by
  apply FreeGroup.ext_hom
  intro x
  rw [← gen_coe, hf, readAt_gen]

end
end XG.Pointed

