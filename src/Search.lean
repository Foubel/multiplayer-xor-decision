import Witness
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find

/-! Executable dovetail. Neither the weights nor a strategy, depth or quotient
are given to the program. Its sole logical input is a proof of termination,
which is erased. A bounded stage is total even before the lifting argument. -/
namespace XG.Search
variable {k m n : ℕ} (q : Table k m n) (t : Targets m)

def Refuted (d : ℕ) : Prop :=
  ∃ a : Fin d → Fin m × Bool, let w := FreeGroup.mk (List.ofFn a)
                              (∀ i, FreeGroup.map (q i) w = 1) ∧ score t w ≠ 1

instance (d : ℕ) : Decidable (Refuted q t d) := by
  unfold Refuted
  infer_instance

theorem refuted_iff : (∃ d, Refuted q t d) ↔ ¬Valid q t := by
  constructor
  · rintro ⟨d,a,ha,hs⟩ h
    exact hs (h _ ha)
  · intro hn
    by_contra he
    apply hn
    rintro ⟨l⟩ hw
    by_contra hs
    apply he
    refine ⟨l.length,l.get,?_⟩
    rw [List.ofFn_get]
    exact ⟨hw,hs⟩

def Stops (d : ℕ) := Refuted q t d ∨ Witness q t d
instance (d : ℕ) : Decidable (Stops q t d) := by unfold Stops; infer_instance

def probe (d : ℕ) : Option Bool :=
  if Refuted q t d then some false else if Witness q t d then some true else none

def Halts := ∃ d, Stops q t d

def run (h : Halts q t) : Bool :=
  !decide (Refuted q t (Nat.find (show ∃ d, Stops q t d from h)))

theorem run_spec (h : Halts q t) :
    (run q t h = true → ∃ d, Witness q t d) ∧ (Valid q t → run q t h = true) := by
  let d := Nat.find (show ∃ d, Stops q t d from h)
  have st : Stops q t d := Nat.find_spec (show ∃ d, Stops q t d from h)
  have iff : run q t h = true ↔ ¬Refuted q t d := by simp [run,d]
  exact ⟨fun h' => ⟨d, Or.resolve_left st (iff.mp h')⟩,
    fun hv => iff.mpr (fun he => (refuted_iff q t).mp ⟨d,he⟩ hv)⟩

theorem terminates (pos : Valid q t → ∃ d, Witness q t d) : Halts q t := by
  by_cases hv : Valid q t
  · obtain ⟨d,hd⟩ := pos hv
    exact ⟨d,Or.inr hd⟩
  · obtain ⟨d,hd⟩ := (refuted_iff q t).mpr hv
    exact ⟨d,Or.inl hd⟩

def Total : Prop := ∀ {k m n} (q : Table k m n) (t : Targets m), Halts q t

def algorithm (h : Total) : Algorithm := fun q t => run q t (h q t)

#print axioms probe
#print axioms run
#print axioms algorithm

end XG.Search
