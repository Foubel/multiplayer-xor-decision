import CycJoin
import CycProof
import CycParse
import BareBound

/-! Binary cost with the modulus supplied as one of the fields.
Only the number of players is fixed when generating the program. -/
namespace XG.Cyclic.Compile
open Bits XG.Cyclic.Parse
open XG.RatPoly (degree)
def program (k : ℕ) : Bits.P :=
  XG.Cyclic.Parse.program k (width k (degree k)) (width_ok k (degree k))
    (fun y => decideAt (degree k) y.q y.t) (solve k (degree k))

def A (k : ℕ) := RatPoly.Compile.factor k (degree k)
def B (k : ℕ) := RatPoly.Compile.power k (degree k) + 1

theorem enough (k : ℕ) (l : List Bool) :
    3*l.length+8 ≤ A k * (l.length+2)^B k :=
  (show 3*l.length+8 ≤ k+3*l.length+8 by omega).trans
    (width_ok k (degree k) l.length)

def answer (k : ℕ) (l : List Bool) :=
  BinaryIO.answer (program k) (A k) (B k) l (enough k l)
def cost (k : ℕ) (l : List Bool) :=
  BinaryIO.bill (program k) (A k) (B k) l (enough k l)

def constant (k : ℕ) :=
  256 * Bits.Wire.factor (program k) ^ 3 * (A k + 1)^(Bits.Wire.power (program k) * 3)
def exponentTime (k : ℕ) :=
  B k * (Bits.Wire.power (program k) * 3)

theorem charge (k : ℕ) (l : List Bool) :
    cost k l ≤ constant k * (l.length+2)^exponentTime k := by
  apply (BinaryIO.complexity (program k) (A k) (B k) l (enough k l)).trans_eq
  unfold Bits.Wire.poly constant exponentTime
  ring

variable {k : ℕ}

theorem correct (y : Game k) : answer k y.wire = decision y.q y.t := by
  apply BinaryIO.answer_eq
  exact congrArg D.num (program_on_wire k (width k (degree k)) (width_ok k (degree k))
    (fun z => decideAt (degree k) z.q z.t) (solve k (degree k)) y)

theorem invalid (l : List Bool) (h : ¬∃ y : Game k, y.wire = l) : answer k l = false := by
  apply BinaryIO.answer_eq
  exact congrArg D.num (program_invalid k (width k (degree k)) (width_ok k (degree k))
    (fun z => decideAt (degree k) z.q z.t) (solve k (degree k)) l h)
theorem tensor (y : Game k) :
    answer k y.wire = true ↔ TensorPerfect y.q y.t := by
  rw [correct, decision_spec, tensor_valid]

def Language (k : ℕ) (l : List Bool) : Prop :=
  ∃ y : Game k, y.wire = l ∧ TensorPerfect y.q y.t

theorem all_strings (k : ℕ) (l : List Bool) :
    (answer k l = true ↔ Language k l) ∧
    cost k l ≤ constant k * (l.length+2)^exponentTime k := by
  refine ⟨⟨?_,?_⟩, charge _ _⟩
  · intro h
    by_cases v : ∃ y : Game k, y.wire = l
    · obtain ⟨y,rfl⟩ := v
      exact ⟨y,rfl,(tensor y).mp h⟩
    · rw [invalid l v] at h
      contradiction
  · rintro ⟨y,rfl,hy⟩
    exact (tensor y).mpr hy
variable {m n r : ℕ}

def canonical (q : Table k m n) (t : Targets m r) (hm : 0 < m) (hr : 1 < r) : Game k :=
  ⟨m,n,n.size + r.size + 1,r,hm,Nat.succ_pos _,(Nat.lt_size_self n).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)),hr,
    (Nat.lt_size_self r).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),q,t⟩

theorem canonical_length (q : Table k m n) (t : Targets m r) (hm : 0 < m) (hr : 1 < r) :
    let h := n.size + r.size + 1
    (canonical q t hm hr).wire.length = h+1+h+m*((k+1)*h) :=
  (canonical q t hm hr).wire_length

theorem law_pos {p : Fin m → ℝ} (hp : Law p) : 0 < m := by
  by_contra! h
  have he : m = 0 := by omega
  subst m
  have := hp.2
  simp at this
theorem serial (k : ℕ) (l : List Bool) :
    (Bits.Serial.readRun (program k) (A k) (B k) l (enough k l)).1 = answer k l ∧
    ((Bits.Serial.readRun (program k) (A k) (B k) l (enough k l)).1 = true ↔ Language k l) ∧
    Bits.Serial.bill (program k) (A k) (B k) l (enough k l) ≤
      constant k * (l.length+2)^exponentTime k := by
  obtain ⟨a,_,_,b⟩ := Bits.Serial.certificate (program k) (A k) (B k) l (enough k l)
  refine ⟨a, ?_, b.trans_eq ?_⟩
  · rw [a]
    exact (all_strings k l).1
  · unfold Bits.Wire.poly constant exponentTime
    ring
def execute (k : ℕ) := Bits.Bare.answer (program k) (A k) (B k)
def bitCost (k : ℕ) := Bits.Bare.cost (program k) (A k) (B k)

theorem execute_eq (k : ℕ) (l : List Bool) :
    execute k l = answer k l :=
  Bits.Bare.answer_eq _ _ _ l (enough k l)

/-- A finite syntax tree, two fixed width parameters and a tariff polynomial
are determined by k before the bit string, or even its length, is supplied. -/
theorem binary (k : ℕ) (l : List Bool) :
    (execute k l = true ↔ Language k l) ∧
    bitCost k l ≤ constant k * (l.length+2)^exponentTime k := by
  rw [execute_eq,bitCost,Bits.Bare.cost_eq _ _ _ _ (enough k l)]
  exact ⟨(all_strings k l).1,(serial k l).2.2⟩

theorem fixed_program (k : ℕ) :
    ∃ (p : Bits.P) (a b C e : ℕ), ∀ l : List Bool,
      3*l.length+8 ≤ a * (l.length+2)^b ∧
      (Bits.Bare.answer p a b l = true ↔ Language k l) ∧
      Bits.Bare.cost p a b l ≤ C * (l.length+2)^e :=
  ⟨program k,A k,B k,constant k,exponentTime k,fun l => ⟨enough k l,binary k l⟩⟩
universe u

theorem on_table (y : Game k) (p : Fin y.m → ℝ) (hp : Law p) :
    (execute k y.wire = true ↔ commutingValue.{u} y.q y.t p = 1) ∧
    (execute k y.wire = true ↔ TensorPerfect y.q y.t) ∧
    (execute k y.wire = true ↔ ∃ d ≤ dim k y.m y.r, PVMAtDim y.q y.t d) ∧
    execute k y.wire = fast y.q y.t ∧
    bitCost k y.wire ≤ constant k * (y.wire.length+2)^exponentTime k := by
  obtain ⟨a,b,c,_,_⟩ := projective.{u} y.q y.t p hp
  have he : execute k y.wire = true ↔ TensorPerfect y.q y.t :=
    by rw [execute_eq,tensor]
  exact ⟨he.trans (a.trans b).symm, he, he.trans c,
    (execute_eq _ _).trans ((correct _).trans (fast_eq _ _).symm), (binary _ _).2⟩

theorem machine_decision (q : Table k m n) (t : Targets m r)
    [NeZero r] (hr : 1 < r) (p : Fin m → ℝ) (hp : Law p) :
    let l := (canonical q t (law_pos hp) hr).wire
    let h := n.size + r.size + 1
    l.length = h+1+h+m*((k+1)*h) ∧
    (execute k l = true ↔ commutingValue.{u} q t p = 1) ∧
    (execute k l = true ↔ TensorPerfect q t) ∧
    (execute k l = true ↔ ∃ d ≤ dim k m r, PVMAtDim q t d) ∧
    execute k l = fast q t ∧
    bitCost k l ≤ constant k * (l.length+2)^exponentTime k :=
  ⟨canonical_length _ _ _ _,on_table (canonical q t _ hr) p hp⟩

#print axioms fixed_program
#print axioms machine_decision
end XG.Cyclic.Compile
