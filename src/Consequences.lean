import Tensor
import Clock
import Search
import Lattices

/-! The exact logical boundary between the algebraic and the analytic / executable parts. -/
namespace XG

def FiniteDetection : Prop :=
  ∀ {k m n} (q : Table k m n) (t : Targets m), Valid q t → Detected q t

def Sufficient : Prop :=
  ∀ {k m n} (q : Table k m n) (t : Targets m), Valid q t → ∃ d, Witness q t d

theorem FiniteDetection.sufficient (h : FiniteDetection) : Sufficient :=
  fun q t hv => Clock.of_detected q t (h q t hv)

theorem Sufficient.total (h : Sufficient) : Search.Total :=
  fun q t => Search.terminates q t (h q t)

theorem Sufficient.realize (h : Sufficient) : FiniteRealization := by
  intro k m n q t p hp
  refine ⟨?_, tensor_to_value q t p hp⟩
  intro hs
  obtain ⟨d,hd⟩ := h q t (value_to_valid q t p hp hs)
  exact Tensor.of_witness q t hd

theorem Search.run_correct {k m n : ℕ} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)
    (hp : Law p) (h : Search.Halts q t) :
    (Search.run q t h = true ↔ commutingValue q t p = 1) ∧
    (Search.run q t h = true ↔ TensorPerfect q t) := by
  obtain ⟨ha,hb⟩ := Search.run_spec q t h
  have hc : Search.run q t h = true → TensorPerfect q t := by
    intro hy
    obtain ⟨d,hd⟩ := ha hy
    exact Tensor.of_witness q t hd
  have hd := hb ∘ value_to_valid q t p hp
  exact ⟨⟨tensor_to_value q t p hp ∘ hc, hd⟩, ⟨hc, hd ∘ tensor_to_value q t p hp⟩⟩

theorem Search.correct (h : Search.Total) : Decides (Search.algorithm h) :=
  fun q t p hp => Search.run_correct q t p hp (h q t)

theorem Search.realize (h : Search.Total) : FiniteRealization := by
  intro k m n q t p hp
  obtain ⟨hv,ht⟩ := Search.correct h q t p hp
  exact hv.symm.trans ht

end XG
