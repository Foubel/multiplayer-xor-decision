import CostPattern

/- Enumeration of positive words of bounded length. -/
namespace XG.RatPoly

theorem words_mem {m d : ℕ} {l : List (Fin m)} : l ∈ words m d ↔ l.length ≤ d := by
  induction d generalizing l with
  | zero => simp [words]
  | succ d ih =>
    cases l with
    | nil => simp [words]
    | cons a t =>
      simp [words, List.mem_flatMap, List.mem_map, List.mem_finRange, ih]

/-- A local choice of enumeration, used only in proofs. -/
@[instance_reducible] noncomputable def patternFT (n s : ℕ) : Fintype (Pattern n s) :=
  Fintype.subtype (words n s).toFinset (fun _ => List.mem_toFinset.trans words_mem)

end XG.RatPoly
