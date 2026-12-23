import BWHWord

/-! The clause subgroup and even clause subgroup from (2.9) and (2.11).
In particular, we use subgroup closure and never normal closure here. -/

namespace XG.BWH

variable {k m n : ℕ} (q : Table k m n) (t : Targets m)

def H : Subgroup (G k n) := Subgroup.closure (Set.range (clause q t))

def HE : Subgroup (G k n) := Subgroup.closure (Set.range
    (fun p : Fin m × Fin m => clause q t p.1 * clause q t p.2))

theorem clause_mem (e : Fin m) : clause q t e ∈ H q t :=
  Subgroup.subset_closure (Set.mem_range_self e)

theorem HE_le : HE q t ≤ H q t := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨a,b⟩,rfl⟩
  exact (H q t).mul_mem (clause_mem q t a) (clause_mem q t b)

theorem word_mem (l : List (Fin m)) : word q t l ∈ H q t := by
  induction l with
  | nil => exact (H q t).one_mem
  | cons a l ih => exact (H q t).mul_mem (clause_mem q t a) ih

theorem word_reverse (l : List (Fin m)) : word q t l.reverse = (word q t l)⁻¹ := by
  have inv : ∀ a, (clause q t a)⁻¹ = clause q t a :=
    fun a => inv_eq_of_mul_eq_one_right (clause_sq q t a)
  simp only [word,List.map_reverse,List.prod_inv_reverse,List.map_map,Function.comp_def,inv]

theorem mem_iff (g : G k n) : g ∈ H q t ↔ ∃ l, word q t l = g := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨e,rfl⟩ := ha
      exact ⟨[e],mul_one _⟩
    | one => exact ⟨[],rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u,rfl⟩ := ha
      obtain ⟨v,rfl⟩ := hb
      exact ⟨u++v,by rw [word,List.map_append,List.prod_append]; rfl⟩
    | inv a _ ha =>
      obtain ⟨u,rfl⟩ := ha
      exact ⟨u.reverse,word_reverse q t u⟩
  · rintro ⟨l,rfl⟩
    exact word_mem q t l

theorem word_mem_even (l : List (Fin m)) (he : Even l.length) : word q t l ∈ HE q t := by
  match l with
  | [] => exact (HE q t).one_mem
  | [a] => obtain ⟨d,h⟩ := he; simp only [List.length_cons,List.length_nil] at h; omega
  | a::b::s =>
    have hp : clause q t a * clause q t b ∈ HE q t :=
      Subgroup.subset_closure ⟨(a,b),rfl⟩
    have hs : Even s.length := by
      obtain ⟨d,h⟩ := he
      simp only [List.length_cons] at h
      exact ⟨d-1,by omega⟩
    rw [word,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← mul_assoc]
    exact (HE q t).mul_mem hp (word_mem_even s hs)

theorem sigma_iff : sigma k n ∈ H q t ↔ ¬ Valid q t := by
  rw [mem_iff,invalid_iff]
  exact exists_congr (word_sigma q t)

theorem sigma_not_iff : sigma k n ∉ H q t ↔ Valid q t := by
  rw [sigma_iff,not_not]

/-- Bene Watts and Helton, Lemma 2.2. At least one player is essential
to conclude even length. The other results also apply at arity zero. -/
theorem sigma_even_iff (hk : 0 < k) : sigma k n ∈ H q t ↔ sigma k n ∈ HE q t := by
  refine ⟨?_,fun h => HE_le q t h⟩
  intro h
  obtain ⟨l,hl⟩ := (mem_iff q t _).mp h
  have he := ((word_sigma q t l).mp hl).even hk
  rw [← hl]
  exact word_mem_even q t l he

#print axioms sigma_iff
#print axioms sigma_even_iff
end XG.BWH
