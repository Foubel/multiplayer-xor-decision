import ChainC1
import ConeLift

/-! Le critère de remplissage est inconditionnel pour toutes les tables. -/
namespace XG.Grid
variable {k m n : ℕ} (q : Table k m n)

theorem killTable : KillTable q :=
  fun S => (ops q S).c1_of_free_basis (BKbasis q S)

theorem fillTable : FillK q := fillK q (killTable q)

theorem lifts_of_corrections (corr : ∀ {k m n} (q : Table k m n), HasCorrections q) :
    Lifts bound := lifts corr killTable

#print axioms XG.Grid.killTable
#print axioms XG.Grid.fillTable
#print axioms XG.Grid.lifts_of_corrections
end XG.Grid
