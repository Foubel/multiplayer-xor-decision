import Search

/-! A uniform wire representation, independent of all type indices.
The payload is the list of k rows of m questions, followed by m signs.
Invalid shapes and out-of-alphabet questions are rejected. -/
namespace XG.Wire

abbrev Raw := ℕ × ℕ × ℕ × List (List ℕ) × List Bool
variable {k m n : ℕ}

def bit (a : ZMod 2) : Bool := decide (a ≠ 0)
def fromBit (b : Bool) : ZMod 2 := if b then 1 else 0
@[simp] theorem from_bit : ∀ a, fromBit (bit a) = a := by decide
@[simp] theorem bit_from (b : Bool) : bit (fromBit b) = b := by cases b <;> decide
@[simp] theorem bit_zero : bit 0 = false := by decide
theorem bit_add : ∀ a b, bit (a+b) = (bit a ^^ bit b) := by decide
theorem bit_neg : ∀ a, bit (-a) = bit a := by decide
theorem bit_inj : Function.Injective bit := Function.LeftInverse.injective from_bit

theorem get_ofFn {α : Type} (f : Fin k → α) (i : Fin k) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  simp [List.getD_eq_getElem?_getD,i.isLt]

def pack (q : Table k m n) (t : Targets m) : Raw :=
  (k,m,n,List.ofFn (fun i => List.ofFn (fun e => (q i e).val)),List.ofFn (fun e => bit (t e)))

variable (r : Raw)

def ask (i e : ℕ) := (r.2.2.2.1.getD i []).getD e 0
def sign (e : ℕ) := r.2.2.2.2.getD e false

def OK : Prop := r.2.2.2.1.length = r.1 ∧ r.2.2.2.2.length = r.2.1 ∧
  (∀ l ∈ r.2.2.2.1, l.length = r.2.1) ∧
  ∀ i < r.1, ∀ e < r.2.1, ask r i e < r.2.2.1

instance : Decidable (OK r) := by unfold OK; infer_instance

def table (h : OK r) : Table r.1 r.2.1 r.2.2.1 :=
  fun i e => ⟨ask r i e, h.2.2.2 _ i.isLt _ e.isLt⟩
def target : Targets r.2.1 := fun e => fromBit (sign r e)

theorem ask_table (h : OK r) (i : Fin r.1) (e : Fin r.2.1) :
    ask r i e = (table r h i e).val := rfl
@[simp] theorem sign_target (e : Fin r.2.1) :
    bit (target r e) = sign r e := bit_from _

variable (q : Table k m n) (t : Targets m)

@[simp] theorem ask_pack (i : Fin k) (e : Fin m) :
    ask (pack q t) i e = (q i e).val := by
  simp only [ask,pack,get_ofFn]

@[simp] theorem sign_pack (e : Fin m) : sign (pack q t) e = bit (t e) := by
  simp only [sign,pack,get_ofFn]

theorem pack_ok : OK (pack q t) := by
  refine ⟨List.length_ofFn,List.length_ofFn,?_,?_⟩
  · intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact List.length_ofFn
  · intro i hi e he
    exact (ask_pack q t ⟨i,hi⟩ ⟨e,he⟩).trans_lt (q _ _).isLt

@[simp] theorem table_pack (h : OK (pack q t)) : table (pack q t) h = q := by
  funext i e
  exact Fin.ext (ask_pack q t i e)

@[simp] theorem target_pack : target (pack q t) = t := by
  funext e
  exact bit_inj ((sign_target _ e).trans (sign_pack q t e))

def solve (f : Algorithm) (x : Raw) : Bool :=
  if h : OK x then f (table x h) (target x) else false

theorem solve_pack (f : Algorithm) : solve f (pack q t) = f q t := by
  rw [solve,dite_eq_left (pack_ok q t),table_pack,target_pack]; rfl

end XG.Wire
