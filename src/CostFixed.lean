import CostJoin
import CostParse
import CostRAMBinaryIO
import CostRAMProbes
import MainResults

/-! A polynomial binary bound for each fixed number of players. The
only input is a bit string. Ill-formed strings receive the answer no. -/
namespace XG.RatPoly.Compile
open Bits Parse

def program (k : ℕ) : Bits.P :=
  Parse.program k (width k (degree k)) (width_ok k (degree k))
    (fun y => decideAt (degree k) y.q y.t) (solve k (degree k))

def A (k : ℕ) := factor k (degree k)
def B (k : ℕ) := power k (degree k)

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

universe u

theorem on_table (y : Game k) (p : Fin y.m → ℝ) (hp : Law p) :
    (answer k y.wire = true ↔
      Binary.Large.Effect.commutingValue.{u} y.q y.t p = 1) ∧
    (answer k y.wire = true ↔ Binary.Factor.Perfect y.q y.t) ∧
    (answer k y.wire = XG.Wire.decideCode (XG.Wire.encodeGame y.q y.t)) ∧
    cost k y.wire ≤ constant k * (y.wire.length+2)^exponentTime k := by
  obtain ⟨_,_,_,_,_,_,h⟩ := XG.main_results.{u}
  obtain ⟨a,b,c,d⟩ := h y.q y.t p hp
  have he := (decision_lattice y.q y.t).trans d.symm
  rw [correct]
  refine ⟨he.trans (b.trans c).symm, he, ?_, charge _ _⟩
  exact Bool.eq_iff_iff.mpr (he.trans ((a.trans b).trans c).symm)

theorem tensor (y : Game k) :
    answer k y.wire = true ↔ Binary.Factor.Perfect y.q y.t := by
  have hm : 0 < (y.m : ℝ) := by exact_mod_cast y.hm
  have hl : Law (fun _ : Fin y.m => (y.m : ℝ)⁻¹) :=
    ⟨fun _ => inv_pos.mpr hm, by simp [hm.ne']⟩
  exact (on_table.{0} y _ hl).2.1

def Language (k : ℕ) (l : List Bool) : Prop :=
  ∃ y : Game k, y.wire = l ∧ Binary.Factor.Perfect y.q y.t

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

#print axioms program
#print axioms answer
#print axioms all_strings
#print axioms on_table
end XG.RatPoly.Compile
