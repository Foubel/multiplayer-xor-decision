import ChainC1
import Cone

/-! The cone filling criteria with the homological input discharged. -/
namespace XG

namespace SimpOps

variable {B : ℕ → Type} [∀ n, Group (B n)] (F : SimpOps B) [∀ n, IsFreeGroup (B n)]

/-- Moore cycles in sufficient dimension depth bound in depth h. -/
theorem c2_free (n h : ℕ) (hh : 2 ≤ h)
    (x : B (n+1)) (hx : x ∈ delta (B (n+1)) (coneQ (n+1) h))
    (cy : ∀ i, i ≤ n+1 → F.d n i x = 1) :
    ∃ u : B (n+2), u ∈ delta (B (n+2)) h ∧
      (∀ i, i ≤ n+1 → F.d (n+1) i u = 1) ∧ F.d (n+1) (n+2) u = x :=
  F.C2 F.c1 n h hh x hx cy

/-- Fill every compatible prescribed boundary, with explicit depth loss. -/
theorem fill_free (n h : ℕ) (hh : 2 ≤ h)
    (a : ℕ → B (n+1)) (ha : ∀ i, i ≤ n+2 → a i ∈ delta (B (n+1)) (coneQ (n+1) h))
    (compat : ∀ i j, i ≤ j → j ≤ n+1 → F.d n i (a (j+1)) = F.d n j (a i)) :
    ∃ u : B (n+2), u ∈ delta (B (n+2)) h ∧ ∀ i, i ≤ n+2 → F.d (n+1) i u = a i :=
  F.fill F.c1 n h hh a ha compat

end SimpOps

end XG
