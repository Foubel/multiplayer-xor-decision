import BareBound

namespace XG.RatPoly.Compile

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

theorem machine_decision {k m n : ℕ} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)
    (hp : Law p) :
    let l := (canonical q t (law_pos hp)).wire
    l.length = n.size + 2 + m * (1 + k * (n.size+1)) ∧
    (execute k l = true ↔ Binary.Large.Effect.commutingValue.{u} q t p = 1) ∧
    (execute k l = true ↔ Binary.Factor.Perfect q t) ∧
    execute k l = Wire.decideCode (Wire.encodeGame q t) ∧
    execute k l = Fast.solve q t ∧
    bitCost k l ≤ constant k * (l.length+2)^exponentTime k := by
  let l := (canonical q t (law_pos hp)).wire
  obtain ⟨len,ef,pf,c,_⟩ := polynomial_decision.{u} q t p hp
  have e := execute_eq k l
  have hf : execute k l = Fast.solve q t :=
    e.trans ((correct (canonical q t (law_pos hp))).trans (Fast.evalAt_eq _ q t).symm)
  exact ⟨len,e ▸ ef,e ▸ pf,e.trans c,hf,(binary _ _).2⟩

#print axioms fixed_program
#print axioms machine_decision
end XG.RatPoly.Compile
