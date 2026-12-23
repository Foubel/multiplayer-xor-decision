import CayWordCancel

/-!
Contrôle indépendant de la présentation par involutions. Un mot se réduit
par paires si et seulement si son produit vaut 1 pour tout choix
d'involutions dans tout groupe. Pour tester la réciproque, le registre
est le produit d'un bit de position et du libre sur les questions.
-/
namespace XG.Cayley

variable {X : Type}

/-- Identity in every group receiving the given involution generators. -/
def InvolutionIdentity (l : List X) : Prop :=
  ∀ (H : Type) [Group H] (f : X → H), (∀ x, f x * f x = 1) → (l.map f).prod = 1

theorem Cancels.identity {l : List X} (h : Cancels l) : InvolutionIdentity l := by
  intro H _ f hf
  induction h with
  | nil => rfl
  | pair u v x _ ih =>
    rw [List.map_append, List.prod_append] at ih
    rw [List.map_append, List.prod_append, List.map_cons, List.map_cons,
      List.prod_cons, List.prod_cons, ← mul_assoc (f x), hf, one_mul, ih]

namespace Word

def turn (x : X) (r : Bool × FreeGroup X) : Bool × FreeGroup X :=
  (!r.1, marked (!r.1) x * r.2)

theorem turn_turn (x : X) : Function.Involutive (turn x) := by
  rintro ⟨s,w⟩
  cases s <;> simp [turn, marked]

def swap (x : X) : Equiv.Perm (Bool × FreeGroup X) :=
  ⟨turn x, turn x, turn_turn x, turn_turn x⟩

theorem swap_twice (x : X) : swap x * swap x = 1 :=
  Equiv.ext (turn_turn x)

theorem read (l : List X) (r : Bool × FreeGroup X) :
    ((l.map swap).prod r).2 = alternating ((l.map swap).prod r).1 l * r.2 := by
  induction l with
  | nil =>
    change r.2 = (1 : FreeGroup X) * r.2
    exact (one_mul _).symm
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, alt_cons]
    let t := (l.map swap).prod r
    change marked (!t.1) x * t.2 = marked (!t.1) x * alternating (!(!t.1)) l * r.2
    rw [Bool.not_not, mul_assoc]
    exact congrArg (marked (!t.1) x * ·) ih

end Word

theorem cancels_iff_identity (l : List X) : Cancels l ↔ InvolutionIdentity l := by
  refine ⟨Cancels.identity, ?_⟩
  intro h
  have he := Word.read l (true,1)
  rw [h _ Word.swap Word.swap_twice, Equiv.Perm.one_apply, mul_one] at he
  exact (Word.alt_one_iff true l).mp he.symm

end XG.Cayley
