import CostFixed
import CostRAMTrace
import CostRAMSerial
import Mathlib.Data.Nat.Size

/-! All tables of nonempty support have a direct binary encoding. This
one uses one extra bit beyond the bit size of n. The algorithm also
accepts other widths and does not have to read n. -/
namespace XG.RatPoly.Compile
open Parse
variable {k m n : ℕ}

def canonical (q : Table k m n) (t : Targets m) (hm : 0 < m) : Game k :=
  ⟨m,n,Nat.size n+1,hm,Nat.succ_pos _,(Nat.lt_size_self n).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),q,t⟩

theorem canonical_length (q : Table k m n) (t : Targets m) (hm : 0 < m) :
    (canonical q t hm).wire.length =
    n.size + 2 + m * (1 + k * (n.size+1)) :=
  (canonical q t hm).wire_length

theorem law_pos {p : Fin m → ℝ} (hp : Law p) : 0 < m := by
  by_contra! h
  have he : m = 0 := by omega
  subst m
  have := hp.2
  simp at this

universe u

theorem polynomial_decision (q : Table k m n) (t : Targets m) (p : Fin m → ℝ) (hp : Law p) :
    let l := (canonical q t (law_pos hp)).wire
    l.length = n.size + 2 + m * (1 + k * (n.size+1)) ∧
    (answer k l = true ↔ Binary.Large.Effect.commutingValue.{u} q t p = 1) ∧
    (answer k l = true ↔ Binary.Factor.Perfect q t) ∧
    answer k l = Wire.decideCode (Wire.encodeGame q t) ∧
    cost k l ≤ constant k * (l.length+2)^exponentTime k :=
  ⟨canonical_length _ _ _,on_table (canonical q t _) p hp⟩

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

#print axioms polynomial_decision
#print axioms serial
end XG.RatPoly.Compile
