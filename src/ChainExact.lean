import ChainBasic

/-!
Short exact sequences and the finite double complex calculation.
Everything is stated in terms of actual chains. The argument for a
resolution uses only the diagonal needed to fill a given cycle.
-/

namespace XG.Chain.Sim
noncomputable section

variable {A B C : Sim}

/-- A degreewise short exact sequence of maps commuting with the faces. -/
structure Short (i : Hom A B) (p : Hom B C) : Prop where
  inj : ∀ n, Function.Injective (i.app n)
  surj : ∀ n, Function.Surjective (p.app n)
  ker : ∀ n x, p.app n x = 0 ↔ ∃ z, i.app n z = x

namespace Short

variable {i : Hom A B} {p : Hom B C} (s : Short i p)
include s

lemma comp (n : ℕ) (x : A.X n) : p.app n (i.app n x) = 0 :=
  (s.ker _ _).mpr ⟨_, rfl⟩

lemma middle {n : ℕ} (hA : A.ExactAt n) (hC : C.ExactAt n) : B.ExactAt n := by
  intro x hx
  obtain ⟨y, hy⟩ := hC _ (p.cycle hx)
  obtain ⟨b, rfl⟩ := s.surj _ y
  have he : p.app n (x - B.bd n b) = 0 := by
    rw [map_sub, ← p.bd, hy, sub_self]
  obtain ⟨z, hz⟩ := (s.ker _ _).mp he
  have hc : A.Cycle n z := i.reflect s.inj (hz.symm ▸ B.cycle_sub hx (B.cycle_bd _ b))
  obtain ⟨u, rfl⟩ := hA _ hc
  refine ⟨i.app _ u + b, ?_⟩
  rw [map_add, i.bd, hz, sub_add_cancel]

lemma left {n : ℕ} (hB : B.ExactAt n) (hC : C.ExactAt (n+1)) : A.ExactAt n := by
  intro x hx
  obtain ⟨y, hy⟩ := hB _ (i.cycle hx)
  have he : C.Cycle (n+1) (p.app (n+1) y) := by
    rw [cycle_succ, p.bd, hy, s.comp]
  obtain ⟨z, hz⟩ := hC _ he
  obtain ⟨b, rfl⟩ := s.surj _ z
  have hk : p.app (n+1) (y - B.bd (n+1) b) = 0 := by
    rw [map_sub, ← p.bd, hz, sub_self]
  obtain ⟨u, hu⟩ := (s.ker _ _).mp hk
  refine ⟨u, s.inj _ ?_⟩
  rw [← i.bd, hu, map_sub, bd_bd, sub_zero, hy]

lemma right {n : ℕ} (hB : B.ExactAt n)
    (hA : ∀ j, n = j+1 → A.ExactAt j) : C.ExactAt n := by
  intro x hx
  obtain ⟨y, rfl⟩ := s.surj _ x
  suffices ∃ z, B.Cycle n z ∧ p.app n z = p.app n y by
    obtain ⟨z, hz, he⟩ := this
    obtain ⟨w, rfl⟩ := hB _ hz
    exact ⟨p.app _ w, by rw [p.bd, he]⟩
  cases n with
  | zero => exact ⟨y, trivial, rfl⟩
  | succ n =>
    rw [cycle_succ, p.bd] at hx
    obtain ⟨u, hu⟩ := (s.ker _ _).mp hx
    have hc : A.Cycle n u := i.reflect s.inj (hu.symm ▸ B.cycle_bd _ y)
    obtain ⟨v, rfl⟩ := hA n rfl _ hc
    exact ⟨y - i.app _ v, by rw [cycle_succ, map_sub, i.bd, hu, sub_self],
      by rw [map_sub, s.comp, sub_zero]⟩

end Short

/-- An arbitrary family of submodules. -/
abbrev Parts (A : Sim) := ∀ n, Submodule ℤ (A.X n)

/-- Exactness with both the given cycle and its filler constrained to lie
in a family of submodules. -/
def ExactIn (A : Sim) (V : A.Parts) (n : ℕ) : Prop :=
  ∀ x ∈ V n, A.Cycle n x → ∃ y ∈ V (n+1), A.bd n y = x

lemma exactIn_top (A : Sim) {n : ℕ} : A.ExactIn (fun _ => ⊤) n ↔ A.ExactAt n := by
  simp [ExactIn, ExactAt]

lemma Hom.ker_exact (p : Hom B C) (surj : ∀ n, Function.Surjective (p.app n))
    {n : ℕ} (hB : B.ExactAt n) (hC : C.ExactAt (n+1)) :
    B.ExactIn (fun j => LinearMap.ker (p.app j)) n := by
  intro x hx h
  obtain ⟨y, hy⟩ := hB _ h
  have he : C.Cycle (n+1) (p.app (n+1) y) := by
    rw [cycle_succ, p.bd, hy]
    exact hx
  obtain ⟨z, hz⟩ := hC _ he
  obtain ⟨b, rfl⟩ := surj _ z
  refine ⟨y - B.bd (n+1) b, ?_, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, ← p.bd, hz, sub_self]
  · rw [map_sub, bd_bd, sub_zero, hy]

/-- Dimension shift with a restricted middle term, without a choice of
linear sections. Only lifts in the two degrees involved are needed. -/
lemma exactIn_cover (f : Hom A B) (U : A.Parts) (V : B.Parts) {n : ℕ}
    (stable : ∀ i x, x ∈ U (i+1) → A.bd i x ∈ U i)
    (im : ∀ i x, x ∈ U i → f.app i x ∈ V i)
    (lift : ∀ x ∈ V n, ∃ y ∈ U n, f.app n y = x)
    (exact : A.ExactIn U n)
    (kernel : ∀ j, n = j+1 → A.ExactIn (fun i => U i ⊓ LinearMap.ker (f.app i)) j) :
    B.ExactIn V n := by
  intro x hx h
  obtain ⟨y, hy, rfl⟩ := lift x hx
  suffices ∃ z ∈ U n, A.Cycle n z ∧ f.app n z = f.app n y by
    obtain ⟨z, hz, hc, he⟩ := this
    obtain ⟨w, hw, rfl⟩ := exact _ hz hc
    exact ⟨f.app _ w, im _ _ hw, by rw [f.bd, he]⟩
  cases n with
  | zero => exact ⟨y, hy, trivial, rfl⟩
  | succ n =>
    rw [cycle_succ, f.bd] at h
    obtain ⟨v, hv, he⟩ := kernel n rfl _ ⟨stable _ _ hy, h⟩ (A.cycle_bd _ y)
    exact ⟨y-v, (U _).sub_mem hy hv.1, by rw [cycle_succ, map_sub, he, sub_self],
      by rw [map_sub, LinearMap.mem_ker.mp hv.2, sub_zero]⟩

namespace Resolution

variable {X : ℕ → Sim} (a : Hom (X 0) A) (d : ∀ p, Hom (X (p+1)) (X p))

/-- The submodule of horizontal cycles, including the augmentation
at horizontal degree zero. -/
def hor : ∀ p, (X p).Parts
  | 0, n => LinearMap.ker (a.app n)
  | p+1, n => LinearMap.ker ((d p).app n)

/-- An augmented double complex with exact rows and acyclic columns
through a finite range gives an acyclic augmentation through that range.
`K` allows the columns to be specified as kernels inside larger groups. -/
theorem vanish (K : ∀ p, (X p).Parts) (m : ℕ)
    (stable : ∀ p n x, x ∈ K p (n+1) → (X p).bd n x ∈ K p n)
    (start : ∀ n, n < m → ∀ x, ∃ y ∈ K 0 n, a.app n y = x)
    (horiz : ∀ p n x, x ∈ K (p+1) n →
      (d p).app n x ∈ K p n ⊓ hor a d p n)
    (row : ∀ p n, p+1+n < m → ∀ x ∈ K p n ⊓ hor a d p n,
      ∃ y ∈ K (p+1) n, (d p).app n y = x)
    (col : ∀ p n, p+n < m → (X p).ExactIn (K p) n) :
    A.Vanish m := by
  have aux (n p : ℕ) (h : p+1+n < m) :
      (X p).ExactIn (fun i => K p i ⊓ hor a d p i) n := by
    induction n generalizing p with
    | zero =>
      exact exactIn_cover (d p) _ _ (stable _) (horiz p) (row p _ h)
        (col _ _ h) (fun j hj => False.elim (Nat.noConfusion hj))
    | succ n ih =>
      apply exactIn_cover (d p) _ _ (stable _) (horiz p) (row p _ h) (col _ _ h)
      intro j hj
      cases hj
      exact ih (p+1) (by omega)
  intro n hn
  rw [← exactIn_top]
  refine exactIn_cover a _ _ (stable 0) (fun _ _ _ => Submodule.mem_top)
      (fun x _ => start n hn x) (col 0 _ (by omega)) ?_
  intro j hj
  exact aux j 0 (by omega)

end Resolution
end
end XG.Chain.Sim
