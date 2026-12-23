import CayDef

/-!
Le mot non signé représente l'identité dans le produit libre d'involutions
exactement quand des effacements de paires adjacentes égales le réduisent
à la liste vide. La traduction en signes alternés conserve sa longueur.
-/
namespace XG.Cayley

variable {X Y : Type}

/-- Réduction complète par suppressions de deux lettres égales voisines. -/
inductive Cancels : List X → Prop
  | nil : Cancels []
  | pair (u v : List X) (x : X) : Cancels (u ++ v) → Cancels (u ++ x :: x :: v)

theorem Cancels.even {l : List X} (h : Cancels l) : Even l.length := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | pair u v x _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n+1, ?_⟩
    simp only [List.length_append, List.length_cons] at hn ⊢
    omega

namespace Word

/-- Erasing the signs in a free reduction gives a sequence of pair deletions. -/
theorem forget_reduction {l r : List (X × Bool)} (h : FreeGroup.Red l r)
    (hr : Cancels (r.map Prod.fst)) : Cancels (l.map Prod.fst) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hr
  | head step _ ih =>
    cases step with
    | not =>
      simp only [List.map_append, List.map_cons] at ih ⊢
      exact Cancels.pair _ _ _ ih

theorem forget_one {l : List (X × Bool)} (h : FreeGroup.mk l = 1) :
    Cancels (l.map Prod.fst) := by
  rw [FreeGroup.one_eq_mk, FreeGroup.Red.exact] at h
  obtain ⟨r, hr, hnil⟩ := h
  obtain rfl := FreeGroup.Red.nil_iff.mp hnil
  exact forget_reduction hr .nil

def orient : Bool → List X → List (X × Bool)
  | _, [] => []
  | s, x :: l => (x,s) :: orient (!s) l

theorem forget_orient (s : Bool) (l : List X) :
    (orient s l).map Prod.fst = l := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [orient, List.map_cons, ih]

theorem length_orient (s : Bool) (l : List X) : (orient s l).length = l.length := by
  simpa only [List.length_map] using congrArg List.length (forget_orient s l)

def marked (s : Bool) (x : X) : FreeGroup X :=
  if s then FreeGroup.of x else (FreeGroup.of x)⁻¹

theorem mk_cons (s : Bool) (x : X) (l : List (X × Bool)) :
    FreeGroup.mk ((x,s) :: l) = marked s x * FreeGroup.mk l := by
  cases s <;> rfl

def alternating (s : Bool) (l : List X) := FreeGroup.mk (orient s l)

theorem alt_cons (s : Bool) (x : X) (l : List X) :
    alternating s (x::l) = marked s x * alternating (!s) l :=
  mk_cons _ _ _

theorem alt_map (f : X → Y) (s : Bool) (l : List X) :
    FreeGroup.map f (alternating s l) = alternating s (l.map f) := by
  induction l generalizing s with
  | nil => exact map_one _
  | cons x l ih =>
    rw [alt_cons, map_mul, ih, List.map_cons, alt_cons]
    cases s <;> simp [marked]

theorem alt_pair (s : Bool) (u v : List X) (x : X) :
    alternating s (u ++ x :: x :: v) = alternating s (u ++ v) := by
  induction u generalizing s with
  | nil =>
    rw [List.nil_append, List.nil_append, alt_cons, alt_cons, Bool.not_not]
    cases s <;> simp [marked]
  | cons y l ih =>
    rw [List.cons_append, List.cons_append, alt_cons, alt_cons, ih]

theorem alt_one_iff (s : Bool) (l : List X) : alternating s l = 1 ↔ Cancels l := by
  constructor
  · intro h
    simpa only [forget_orient] using (forget_one (l := orient s l) h)
  · intro h
    induction h with
    | nil => rfl
    | pair u v x _ ih => rw [alt_pair, ih]

end Word
end XG.Cayley
