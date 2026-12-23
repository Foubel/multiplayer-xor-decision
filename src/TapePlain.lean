import TapeInput

namespace XG.Tape
open Turing PartrecToTM2

def digit (b : Bool) : Γ' := bif b then .bit1 else .bit0
def cell (b : Bool) : Symbol :=
  (false,Function.update (fun _ => none) K'.main (some (digit b)))
def separator : Symbol :=
  (true,Function.update (fun _ => none) K'.main (some Γ'.cons))

def input (l : List Bool) : List Symbol := separator :: cell true :: l.map cell

theorem trNext {n : ℕ} (h : 0 < n) (b : Bool) :
    trNat (next n b) = digit b :: trNat n := by
  have hn := Num.to_of_nat n
  unfold trNat
  cases hN : (n : Num) with
  | zero =>
    rw [hN] at hn
    change 0 = n at hn
    omega
  | pos p =>
    rw [hN,Num.cast_pos] at hn
    cases b
    · have h0 : (next n false : Num) = Num.pos p.bit0 := by
        apply Num.to_nat_inj.mp
        rw [Num.to_of_nat,Num.cast_pos,PosNum.cast_bit0,hn]
        rfl
      rw [h0]
      rfl
    · have h1 : (next n true : Num) = Num.pos p.bit1 := by
        apply Num.to_nat_inj.mp
        rw [Num.to_of_nat,Num.cast_pos,PosNum.cast_bit1,hn]
        rfl
      rw [h1]
      rfl

theorem trWrite (l : List Bool) :
    (trNat (write l)).reverse = Γ'.bit1 :: l.map digit := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [write_append,trNext (lt_of_le_of_lt (Nat.zero_le _) (write_gt l)),
      List.reverse_cons,ih,List.map_append]
    rfl

theorem word_write (l : List Bool) : word (write l) = input l := by
  unfold word TM2to1.trInit
  simp only [trList,List.reverse_append,trWrite,List.reverse_singleton,List.cons_append,
    List.nil_append]
  erw [List.map_cons,List.map_cons,List.map_map]
  rfl

theorem input_length (l : List Bool) : (input l).length = l.length + 2 := by simp [input]

theorem input_injective : Function.Injective (fun l => ListBlank.mk (input l)) := by
  intro l m h
  simp only [← word_write] at h
  have := congrArg read (word_injective h)
  simpa only [read_write] using this

def StreamDecision (f : List Bool → Bool) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine Symbol Q),
    ∀ l, (TM0.eval M (input l)).map answer = Part.some (f l)

theorem stream {f : List Bool → Bool} (hf : Computable f) : StreamDecision f := by
  obtain ⟨Q,fi,ii,M,h⟩ := decide (hf.comp read_primrec.to_comp)
  refine ⟨Q,fi,ii,M,fun l => ?_⟩
  rw [← word_write,(h _).2]
  simp only [read_write]

#print axioms stream
#print axioms input_injective
end XG.Tape
