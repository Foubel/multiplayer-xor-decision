import ConeTable
import Split

/-! Identification du noyau en axes T avec la base libre de (1).
Les références sont des colonnes indépendantes du degré et du sous-ensemble
d'axes retenu sous M. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} (q : Table k m n) (T M : Finset (Fin k)) (X : Type)

/-- Une référence par classe dans le bloc M. -/
def ref (w : Q q M) : Fin m := (bar_surj q M w).choose
@[simp] theorem bar_ref (w : Q q M) : bar q M (ref q M w) = w :=
  (bar_surj q M w).choose_spec

def refW : W q M →* FreeGroup (Fin m) := FreeGroup.map (ref q M)

@[simp] theorem proj_refW (w : W q M) : proj q M (refW q M w) = w := by
  unfold proj refW
  rw [FreeGroup.map.comp, show bar q M ∘ ref q M = id from funext (bar_ref q M)]
  exact FreeGroup.map.id _

def cRef (w : Q q M) : Letters q T X :=
  ⟨col q X (ref q M w), fun _ _ _ => rfl⟩

theorem emb_ref (w : W q M) :
    emb q T X (FreeGroup.map (cRef q T M X) w) = const q X (refW q M w) := by
  unfold emb refW const
  rw [FreeGroup.map.comp, FreeGroup.map.comp]
  rfl

variable [Nonempty X]

/-- Le choix de la case ne sert qu'à définir la fonction. -/
def cBar (a : Letters q T X) : Q q M :=
  bar q M (a.1.val (fun _ => Classical.arbitrary X))

@[simp] theorem cBar_ref (w : Q q M) : cBar q T M X (cRef q T M X w) = w := bar_ref _ _ _

theorem cRef_section : Function.RightInverse (cRef q T M X) (cBar q T M X) :=
  cBar_ref _ _ _ _

abbrev Fixed := Split.Letter (cBar q T M X) (cRef q T M X)
abbrev Index := Split.Index (cBar q T M X) (cRef q T M X)

variable {T M X} {Y : Type} [Nonempty Y]

theorem cBar_eq (h : T ⊆ M) (a : Letters q T X) (u : Fin k → X) :
    cBar q T M X a = bar q M (a.1.val u) := bar_eq.mpr (Cell.joined a.2 h _ _)

theorem cBar_reindex (h : T ⊆ M) (f : X → Y) (a : Letters q T Y) :
    cBar q T M X (reindex T f a) = cBar q T M Y a :=
  (cBar_eq q h a (f ∘ fun _ => Classical.arbitrary X)).symm

theorem cBar_emb (h : T ⊆ M) (u : Fin k → X) (x : FreeGroup (Letters q T X)) :
    proj q M (eval q u (emb q T X x)) = FreeGroup.map (cBar q T M X) x := by
  unfold proj eval emb
  simp only [FreeGroup.map.comp]
  exact congrArg (fun f => FreeGroup.map f x) (funext fun a => (cBar_eq q h a u).symm)

theorem emb_mem_A (h : T ⊆ M) (x : FreeGroup (Letters q T X)) :
    emb q T X x ∈ A q T M X ↔ FreeGroup.map (cBar q T M X) x = 1 := by
  constructor
  · intro hx
    rw [← cBar_emb q h (fun _ => Classical.arbitrary X)]
    exact (mem_A.mp hx).2 _
  · intro hx
    exact mem_A.mpr ⟨emb_mem q _, fun u => (cBar_emb q h u _).trans hx⟩

def kerToA (h : T ⊆ M) (X : Type) [Nonempty X] :
    (FreeGroup.map (cBar q T M X)).ker →* A q T M X :=
  ((emb q T X).comp (FreeGroup.map (cBar q T M X)).ker.subtype).codRestrict _
    (fun z => (emb_mem_A q h z.1).mpr z.2)

theorem kerToA_bijective (h : T ⊆ M) (X : Type) [Nonempty X] :
    Function.Bijective (kerToA q h X) := by
  constructor
  · intro x y he
    exact Subtype.ext (emb_injective q T X (congrArg (fun z : A q T M X => z.1) he))
  · rintro ⟨x,hx⟩
    obtain ⟨w,rfl⟩ := A_axis hx
    exact ⟨⟨w,(emb_mem_A q h w).mp hx⟩,rfl⟩

/-- La liberté explicite du noyau en chaque ensemble d'indices non vide. -/
def basis (h : T ⊆ M) (X : Type) [Nonempty X] :
    FreeGroup (Index q T M X) ≃* A q T M X :=
  (Split.kernelEquiv _ _ (cRef_section q T M X)).trans
    (MulEquiv.ofBijective _ (kerToA_bijective q h X))

theorem basis_val (h : T ⊆ M) (w : FreeGroup (Index q T M X)) :
    (basis q h X w).1 =
      emb q T X (Split.embed (cBar q T M X) (cRef q T M X) w) := rfl

/-- Lettre éventuellement effacée si elle est la référence de sa classe. -/
def atom (w : W q M) (a : Letters q T X) : G q X :=
  const q X (refW q M w) *
    (FreeGroup.of a.1 * (FreeGroup.of (col q X (ref q M (cBar q T M X a))))⁻¹) *
    (const q X (refW q M w))⁻¹

theorem basis_of (h : T ⊆ M) (w : W q M) (a : Fixed q T M X) :
    (basis q h X (FreeGroup.of (w,a))).1 = atom q w a.1 := by
  rw [basis_val, Split.embed_of, map_mul, map_mul, map_inv, emb_ref,
      Split.base, map_mul, map_inv]
  rfl

theorem atom_zero (w : W q M) {a : Letters q T X}
    (e : a = cRef q T M X (cBar q T M X a)) : atom q w a = 1 := by
  have ha : a.1 = col q X (ref q M (cBar q T M X a)) := congrArg Subtype.val e
  unfold atom
  rw [ha, mul_inv_cancel, mul_one, mul_inv_cancel]

theorem pull_atom (h : T ⊆ M) (f : X → Y) (w : W q M) (a : Letters q T Y) :
    pull q f (atom q w a) = atom q w (reindex T f a) := by
  unfold atom
  rw [map_mul, map_mul, map_inv, map_mul, map_inv, pull_const, cBar_reindex q h]
  unfold pull
  rw [FreeGroup.map.of, FreeGroup.map.of]
  rfl

theorem atom_mem (h : T ⊆ M) (w : W q M) (a : Letters q T X) :
    atom q w a ∈ A q T M X := by
  by_cases e : a = cRef q T M X (cBar q T M X a)
  · rw [atom_zero q w e]
    exact Subgroup.one_mem _
  · rw [← basis_of q h w (⟨a,e⟩ : Fixed q T M X)]
    exact Subtype.property _

theorem atom_mono {U : Finset (Fin k)} (h : T ⊆ U) (w : W q M) (a : Letters q T X) :
    atom q w a = atom q w (⟨a.1, fun u v p => a.2 u v (fun j hj => p j (h hj))⟩ :
      Letters q U X) := rfl

/-- Une restriction de la base (1) est encore une lettre de (1) ou l'unité. -/
theorem basis_pull (h : T ⊆ M) (f : X → Y) (i : Index q T M Y) :
    pullA q T M f (basis q h Y (FreeGroup.of i)) = 1 ∨
    ∃ j : Index q T M X, pullA q T M f (basis q h Y (FreeGroup.of i)) =
      basis q h X (FreeGroup.of j) := by
  rcases i with ⟨w,a⟩
  let z := reindex T f a.1
  have he : (pullA q T M f (basis q h Y (FreeGroup.of (w,a)))).1 = atom q w z := by
    change pull q f (basis q h Y (FreeGroup.of (w,a))).1 = _
    rw [basis_of q h, pull_atom q h]
  by_cases e : z = cRef q T M X (cBar q T M X z)
  · exact Or.inl (Subtype.ext (he.trans (atom_zero q w e)))
  · exact Or.inr ⟨(w,⟨z,e⟩), Subtype.ext (he.trans (basis_of q h w ⟨z,e⟩).symm)⟩

end
end XG.Grid
