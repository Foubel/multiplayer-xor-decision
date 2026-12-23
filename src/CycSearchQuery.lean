import CycSearchBorn

/-!
A query uses only natural numbers and lists. The coefficients are ordered
by exponents 0 through r−1. They need no choice of numerical precision.
-/
namespace XG.Cyclic.Code

namespace Phase
variable {r : ℕ}

def coeffs (f : Phase r) : List ℕ := List.ofFn fun i : Fin r => f i.val

def readCoeffs (l : List ℕ) : Phase r := fun j => l.getD j.val 0

@[simp] theorem coeffs_length (f : Phase r) : (coeffs f).length = r := List.length_ofFn

@[simp] theorem read_coeffs [NeZero r] (f : Phase r) : readCoeffs (coeffs f) = f := by
  funext j
  have he := Wire.get_ofFn (fun i : Fin r => f i.val) ⟨j.val,ZMod.val_lt j⟩ 0
  exact he.trans (congrArg f (ZMod.natCast_zmod_val j))

end Phase

/- Keep the integer tables of the intermediate products. Without this
step, a new product may recompute whole convolutions for each entry.
The evaluation also skips unmarked basis vectors. -/
namespace Eager
variable {r : ℕ} [NeZero r]

def dense (f : Phase r) : Vector ℕ r := Vector.ofFn fun i : Fin r => f i.val

def read (f : Vector ℕ r) : Phase r := fun j => f[j.val]'(ZMod.val_lt j)

theorem read_dense (f : Phase r) : read (dense f) = f := by
  funext j
  simp [dense,read]

def product {k : ℕ} (f : Fin k → Phase r) : Vector ℕ r :=
  (List.finRange k).foldr
    (fun i z => dense (Phase.conv (read (dense (f i))) (read z))) (dense (Phase.monomial 0))

theorem read_product {k : ℕ} (f : Fin k → Phase r) :
    read (product f) = Phase.product f := by
  unfold product Phase.product
  generalize List.finRange k = l
  induction l with
  | nil => exact read_dense _
  | cons i l ih => rw [List.foldr_cons,List.foldr_cons,read_dense,ih,read_dense]

variable (a : Raw) (w : Model) [NeZero (modulus a)] (j : Fin a.2.1)
  (u : Fin a.1 → ZMod (modulus a))

def row (x : BasisIdx a.1 w.1) : Vector ℕ (modulus a) :=
  dense (∑ y : BasisIdx a.1 w.1, if (value w.2.2 (Wire.vec y)).isSome then
    Phase.conv (read (product (fun i : Fin a.1 =>
      projectEntry a w i (Wire.ask (base a) i j) (u i) (x i) (y i)))) (amplitude a w y)
    else 0)

theorem read_row (x : BasisIdx a.1 w.1) :
    read (row a w j u x) = component a w j u x := by
  rw [row,read_dense,component]
  apply Finset.sum_congr rfl
  intro y _
  rw [read_product]
  cases he : value w.2.2 (Wire.vec y) <;> simp [amplitude,inkAt,he,Phase.amp,Phase.conv_zero]

def coefficients : List ℕ :=
  Phase.coeffs (∑ x : BasisIdx a.1 w.1, let c := read (row a w j u x)
    Phase.conv c (Phase.conj c))

theorem coefficients_eq : coefficients a w j u = Phase.coeffs (numerator a w j u) := by
  simp only [coefficients,read_row,numerator]

end Eager

/-- A list of r counts and a positive common denominator. -/
abbrev BornData := List ℕ × ℕ

noncomputable def evalBorn (r : ℕ) [NeZero r] (z : BornData) : ℂ :=
  Phase.eval (r := r) (Phase.readCoeffs z.1) / (z.2 : ℂ)

theorem evalBorn_coeffs {r : ℕ} [NeZero r] (f : Phase r) (d : ℕ) :
    evalBorn r (Phase.coeffs f,d) = Phase.eval f / (d : ℂ) := by
  rw [evalBorn,Phase.read_coeffs]

def encodeAnswers {k r : ℕ} (u : Fin k → ZMod r) : List ℕ :=
  List.ofFn (fun i => (u i).val)

variable (a : Raw) (w : Model)

def answers (l : List ℕ) (i : Fin a.1) : ZMod (modulus a) := l.getD i.val 0

theorem answers_encode [NeZero (modulus a)] (u : Fin a.1 → ZMod (modulus a)) :
    answers a (encodeAnswers u) = u := by
  funext i
  rw [answers,encodeAnswers,Wire.get_ofFn,ZMod.natCast_zmod_val]

theorem encode_answers (l : List ℕ) (hl : l.length = a.1) (hv : ∀ b ∈ l, b < modulus a) :
    encodeAnswers (answers a l) = l := by
  apply List.ext_getElem (List.length_ofFn.trans hl.symm)
  intro i hi hi'
  rw [List.getElem_ofFn,answers,ZMod.val_natCast]
  change l.getD i 0 % modulus a = l[i]
  simp [List.getD_eq_getElem?_getD,hi',Nat.mod_eq_of_lt (hv _ (List.getElem_mem hi'))]

/-- Verify a model and return the exact Born probability of a tuple of
answers at clause j. Out-of-range entries and wrong arities are rejected. -/
def born (j : ℕ) (l : List ℕ) : Option BornData :=
  if h : OK a ∧ Positive a w ∧ j < a.2.1 ∧ l.length = a.1 ∧ ∀ b ∈ l, b < modulus a then
    letI := nz a h.1
    some (Eager.coefficients a w ⟨j,h.2.2.1⟩ (answers a l),denominator a w)
  else none

theorem born_isSome (j : ℕ) (l : List ℕ) :
    (born a w j l).isSome = true ↔
      OK a ∧ Positive a w ∧ j < a.2.1 ∧ l.length = a.1 ∧ ∀ b ∈ l, b < modulus a := by
  unfold born
  split
  · exact ⟨fun _ => by assumption,fun _ => rfl⟩
  · rename_i h
    exact ⟨fun e => by contradiction,fun hg => (h hg).elim⟩

theorem born_eq [NeZero (modulus a)] (h : OK a) (hp : Positive a w)
    (j : Fin a.2.1) (u : Fin a.1 → ZMod (modulus a)) :
    born a w j (encodeAnswers u) =
      some (Phase.coeffs (numerator a w j u),denominator a w) := by
  have hv : ∀ b ∈ encodeAnswers u, b < modulus a := by
    intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact ZMod.val_lt _
  rw [born,dite_eq_left ⟨h,hp,j.isLt,List.length_ofFn,hv⟩,answers_encode,Eager.coefficients_eq]

/-- No spurious successes, including on malformed raw queries. The
evaluation is the probability of the strategy built from this model. -/
theorem born_spec {j : ℕ} {l : List ℕ} {z : BornData} (hb : born a w j l = some z) :
    ∃ (h : OK a) (hp : Positive a w) (e : Fin a.2.1) (u : Fin a.1 → ZMod (modulus a)),
      letI : NeZero (modulus a) := nz a h
      e.val = j ∧ encodeAnswers u = l ∧ z.1.length = modulus a ∧
      z.2 = denominator a w ∧ 0 < z.2 ∧
      evalBorn (modulus a) z = ((Realize.strategy a w h hp).probability (table a h) e u : ℂ) := by
  obtain ⟨h,hp,hj,hl,hv⟩ :=
    (born_isSome a w j l).mp (Option.isSome_iff_exists.mpr ⟨z,hb⟩)
  let := nz a h
  let e : Fin a.2.1 := ⟨j,hj⟩
  let u := answers a l
  have hu : encodeAnswers u = l := encode_answers a l hl hv
  have he := born_eq a w h hp e u
  rw [hu,show e.val = j from rfl,hb] at he
  rw [Option.some.inj he]
  refine ⟨h,hp,e,u,rfl,hu,Phase.coeffs_length _,rfl,Realize.denominator_pos a w h hp,?_⟩
  exact (evalBorn_coeffs _ _).trans (Realize.probability_eq a w h hp e u)

#print axioms born_isSome
#print axioms born_eq
#print axioms born_spec
end XG.Cyclic.Code
