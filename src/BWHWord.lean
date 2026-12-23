import BWHGroup

/-! A group word of clauses equals the central sign precisely when it
is a refutation. No normal form theorem for a graph product is used. -/
namespace XG.BWH

variable {k m n : ℕ}

def bit (k n : ℕ) (b : ZMod 2) : G k n := if b = 0 then 1 else sigma k n

theorem bit_zero (k n : ℕ) : bit k n 0 = 1 := by simp [bit]
theorem bit_one (k n : ℕ) : bit k n 1 = sigma k n := by simp [bit]

theorem bit_mul (k n : ℕ) (a b : ZMod 2) : bit k n (a+b) = bit k n a * bit k n b := by
  have z : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
  rcases z a with rfl|rfl <;> rcases z b with rfl|rfl <;>
    simp only [zero_add,add_zero,bit_zero,bit_one,one_mul,mul_one]
  rw [show (1:ZMod 2)+1 = 0 by decide,bit_zero]
  exact (square none).symm

theorem bit_sigma (k n : ℕ) (a : ZMod 2) : bit k n a = sigma k n ↔ a = 1 := by
  have f : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases f a with rfl|rfl
  · simp [bit_zero,(sigma_ne_one k n).symm]
  · simp [bit_one]

section Product
variable {A E : Type} [Group A]

theorem separate (u v : E → A) (h : ∀ a b, Commute (u a) (v b)) (l : List E) :
    (l.map (fun a => u a * v a)).prod = (l.map u).prod * (l.map v).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    apply Commute.mul_mul_mul_comm
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    exact (h b a).symm

theorem pick {i : Fin k} (f : Fin k → A) (tail : ∀ j, i ≠ j → f j = 1)
    (l : List (Fin k)) (hl : l.Nodup) (hi : i ∈ l) : (l.map f).prod = f i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons,List.prod_cons]
    by_cases h : i = j
    · subst j
      have e : (l.map f).prod = 1 := by
        apply List.prod_eq_one
        intro a ha
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
        exact tail b (fun eq => hl.1 (eq.symm ▸ hb))
      rw [e,mul_one]
    rw [tail j h,one_mul]
    exact ih hl.2 ((List.mem_cons.mp hi).resolve_left h)

end Product

variable (q : Table k m n) (t : Targets m)

def block (p : List (Fin k)) (e : Fin m) : G k n :=
  (p.map fun i => x i (q i e)).prod * bit k n (t e)

/-- Equation (2.9). -/
def clause : Fin m → G k n := block q t (List.finRange k)

def word (l : List (Fin m)) : G k n := (l.map (clause q t)).prod

theorem block_comm {i : Fin k} {p : List (Fin k)} (hi : i ∉ p) (e f : Fin m) :
    Commute (x i (q i e)) (block q t p f) := by
  apply Commute.mul_right
  · apply Commute.list_prod_right
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact disjoint i j (fun eq => hi (eq.symm ▸ hj)) _ _
  · unfold bit
    split
    · exact Commute.one_right _
    · exact central _ _

theorem layout (l : List (Fin m)) (p : List (Fin k)) (hp : p.Nodup) :
    (l.map (block q t p)).prod =
      (p.map fun i => ((l.map (q i)).map (x i)).prod).prod * bit k n (l.map t).sum := by
  induction p with
  | nil =>
    simp only [List.map_nil,List.prod_nil,one_mul]
    induction l with
    | nil => exact (bit_zero k n).symm
    | cons e l ih =>
      rw [List.map_cons,List.prod_cons,List.map_cons,List.sum_cons,bit_mul,ih]
      simp only [block,List.map_nil,List.prod_nil,one_mul]
  | cons i p ih =>
    obtain ⟨hi,hp⟩ := List.nodup_cons.mp hp
    have e : block q t (i::p) = fun e => x i (q i e) * block q t p e := by
      funext a
      simp only [block,List.map_cons,List.prod_cons,mul_assoc]
    rw [e,separate _ _ (block_comm q t hi),ih hp,List.map_cons,List.prod_cons,
      List.map_map,mul_assoc]
    rfl

theorem word_eq (l : List (Fin m)) (h : ∀ i, Cayley.Cancels (l.map (q i))) :
    word q t l = bit k n (l.map t).sum := by
  rw [word,clause,layout q t l _ (List.nodup_finRange _)]
  have he : ((List.finRange k).map fun i => ((l.map (q i)).map (x i)).prod).prod = 1 := by
    apply List.prod_eq_one
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (h i).identity _ (x i) (fun v => square (some (i,v)))
  rw [he,one_mul]

theorem clause_sq (e : Fin m) : clause q t e * clause q t e = 1 := by
  have h : ∀ i, Cayley.Cancels ([e,e].map (q i)) :=
    fun i => Cayley.Cancels.pair [] [] _ .nil
  have hh := word_eq q t [e,e] h
  have he : ∀ b : ZMod 2, b+b = 0 := by decide
  simpa only [word,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    he,bit_zero,List.prod_cons,List.prod_nil,mul_one] using hh

variable {A : Type} [Group A]

theorem probe_clause (i : Fin k) (f : Fin n → A) (hf : ∀ v, f v * f v = 1) (e : Fin m) :
    probe i f hf (clause q t e) = f (q i e) := by
  have hb : probe i f hf (bit k n (t e)) = 1 := by
    unfold bit
    split
    · exact map_one _
    · exact probe_sigma _ _ _
  rw [clause,block,map_mul,hb,mul_one,map_list_prod,List.map_map]
  let g : Fin k → A := fun j => probe i f hf (x j (q j e))
  have he : ∀ j, i ≠ j → g j = 1 := by
    intro j h
    exact (probe_x i j f hf _).trans (ite_eq_right h)
  exact (pick g he _ (List.nodup_finRange _) (List.mem_finRange i)).trans
    ((probe_x i i f hf _).trans (ite_eq_left rfl))

theorem word_sigma (l : List (Fin m)) : word q t l = sigma k n ↔ Refutes q t l := by
  constructor
  · intro h
    have hc : ∀ i, Cayley.Cancels (l.map (q i)) := by
      intro i
      apply (Cayley.cancels_iff_identity _).mpr
      intro M _ f hf
      have e := congrArg (probe i f hf) h
      rw [word,map_list_prod,List.map_map,probe_sigma] at e
      simp only [Function.comp_def,probe_clause] at e
      simpa only [List.map_map,Function.comp_def] using e
    exact ⟨hc, (bit_sigma _ _ _).mp ((word_eq q t _ hc).symm.trans h)⟩
  · intro h
    exact (word_eq q t _ h.1).trans ((bit_sigma _ _ _).mpr h.2)

#print axioms clause_sq
#print axioms word_sigma
end XG.BWH
