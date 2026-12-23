import Words
import DepthAPI

/-! Tableaux sur tous les axes à la fois. Les sous-groupes par axes s'incluent
dans le même groupe libre pour que les comparaisons de restrictions soient littérales.
L'origine formelle commune est déjà omise des libres. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} (q : Table k m n) (T M : Finset (Fin k)) (X : Type)

/-- Équivalence engendrée par les égalités de lecture du bloc. -/
inductive Joined : Fin m → Fin m → Prop
  | refl (a : Fin m) : Joined a a
  | step {a b : Fin m} (i : Fin k) (hi : i ∈ M) (h : q i a = q i b) : Joined a b
  | symm {a b : Fin m} : Joined a b → Joined b a
  | trans {a b c : Fin m} : Joined a b → Joined b c → Joined a c

def join : Setoid (Fin m) where
  r := Joined q M
  iseqv := ⟨Joined.refl, Joined.symm, Joined.trans⟩

abbrev Q := Quotient (join q M)
abbrev W := FreeGroup (Q q M)
def bar : Fin m → Q q M := Quotient.mk (join q M)
def proj : FreeGroup (Fin m) →* W q M := FreeGroup.map (bar q M)

/-- La lecture i ne change pas si l'on modifie uniquement la coordonnée i. -/
@[ext] structure Cell where
  val : (Fin k → X) → Fin m
  read : ∀ i u v, (∀ j, j ≠ i → u j = v j) → q i (val u) = q i (val v)

abbrev G := FreeGroup (Cell q X)

variable {q X} {Y Z : Type}

def Cell.Uses (a : Cell q X) (T : Finset (Fin k)) : Prop :=
  ∀ u v, (∀ j ∈ T, u j = v j) → a.val u = a.val v

def Cell.reindex (f : X → Y) (a : Cell q Y) : Cell q X where
  val u := a.val (f ∘ u)
  read i _ _ h := a.read i _ _ (fun j hj => congrArg f (h j hj))

variable (q)

def col (X : Type) (e : Fin m) : Cell q X where
  val _ := e
  read _ _ _ _ := rfl

def pull (f : X → Y) : G q Y →* G q X := FreeGroup.map (Cell.reindex f)
def const (X : Type) : FreeGroup (Fin m) →* G q X := FreeGroup.map (col q X)
def eval (u : Fin k → X) : G q X →* FreeGroup (Fin m) := FreeGroup.map (fun a => a.val u)

variable (X)

/-- Libre des tableaux qui ne dépendent que des axes de T. -/
abbrev Letters := {a : Cell q X // a.Uses T}
def emb : FreeGroup (Letters q T X) →* G q X := FreeGroup.map Subtype.val
def axis : Subgroup (G q X) := (emb q T X).range

/-- Noyau dans le sous-groupe par axes. Sur les axes sous M, une seule case
suffit à tester le noyau. La quantification évite de choisir une case. -/
def A : Subgroup (G q X) :=
  axis q T X ⊓ ⨅ u : Fin k → X, ((proj q M).comp (eval q u)).ker

abbrev K := A q T T X

/-- Profondeur intrinsèque mesurée dans le noyau. -/
def rel (b : ℕ) : Subgroup (G q X) :=
  (delta (A q T M X) b).map (A q T M X).subtype

/-- Paramètres initiaux, tous les temps égaux à zéro. -/
def start {k : ℕ} {X : Type} : Fin k → X → Bool := fun _ _ => false

/-- Nombre de couleurs du bloc, y compris le cas auxiliaire. -/
def colors {k : ℕ} (M : Finset (Fin k)) := max 1 (k - M.card)

def price {k : ℕ} (M : Finset (Fin k)) (ℓ b : ℕ) := 1 + ℓ * (b * colors M)

/-- Interface des §§3–5. Les valeurs de C hors du noyau pertinent sont
indifférentes. Les temps des paramètres marqués peuvent varier par sommet. -/
structure Correction (b : ℕ) where
  C : ∀ {X : Type} [Nonempty X], (Fin k → X → Bool) → G q X → G q X
  one : ∀ {X : Type} [Nonempty X] (t : Fin k → X → Bool), C t 1 = 1
  natural : ∀ {X Y : Type} [Nonempty X] [Nonempty Y]
    (f : X → Y) (t : Fin k → Y → Bool) (z : G q Y), z ∈ A q M M Y →
    pull q f (C t z) = C (fun i => t i ∘ f) (pull q f z)
  axes : ∀ {X : Type} [Nonempty X] (t : Fin k → X → Bool) (z : G q X)
    (T V : Finset (Fin k)), T ⊆ M → z ∈ A q T M X →
    (∀ i, i ∉ V → ∀ x, t i x = false) → C t z ∈ axis q (T ∪ V) X
  weight : ∀ {X : Type} [Nonempty X] (t : Fin k → X → Bool) (z : G q X),
    z ∈ A q M M X → C t z ∈ delta (G q X) (b+1)
  vanish : ∀ {X : Type} [Nonempty X] (t : Fin k → X → Bool) (z : G q X),
    z ∈ A q M M X → ∀ i, i ∉ M → (∀ x, t i x = true) → C t z = 1
  protect : ∀ {X : Type} [Nonempty X] (z : G q X) (T P : Finset (Fin k)),
    T ⊆ M → T ⊆ P → ¬P ⊆ M → z ∈ A q T M X → C start z ∈ rel q T P X b
  raise : ∀ {X : Type} [Nonempty X] (z : G q X) (T : Finset (Fin k)) (ℓ : ℕ),
    T ⊆ M → 1 ≤ ℓ → z ∈ rel q T M X ℓ →
    z ∈ delta (G q X) (price M ℓ b) →
    (∀ i, i ∉ M → z ∈ rel q T (insert i M) X (price M ℓ b)) →
    C start z⁻¹ * z ∈ rel q T M X (ℓ+1)

def HasCorrections : Prop :=
  ∀ M : Finset (Fin k), 3 ≤ M.card → ∀ b : ℕ, 2 ≤ b → Nonempty (Correction q M b)

end
end XG.Grid
