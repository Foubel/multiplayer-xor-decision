import ChainGroup

/-!
Two uses of augmented resolutions. Horizontal contractions are chosen
in each vertical degree separately. The second version removes a
quotient by correcting the lift one horizontal degree further.
-/

namespace XG.Chain
noncomputable section

section Alternating
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma alt_sq (d : ℕ → B →ₗ[ℤ] C) (e : ℕ → A →ₗ[ℤ] B)
    (k : ℕ) (h : ∀ i j, i ≤ j → j < k → ∀ u, d i (e (j+1) u) = d j (e i u))
    (x : A) : alt d k (alt e (k+1) x) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : d k (alt e (k+1) x) = alt d (k+1) (e (k+1) x) := by
      rw [alt_apply, map_alt, alt_apply]
      exact alt_congr fun i hi => (h i k (by omega) (by omega) x).symm
    rw [alt_step e, map_add, map_smul]
    conv_lhs =>
      lhs
      rw [alt_step, ih (fun i j a b => h i j a (by omega)), zero_add, he]
    rw [sign_next, neg_smul, add_neg_cancel]

lemma alt_insert (d : ℕ → B →ₗ[ℤ] C) (e : ℕ → A →ₗ[ℤ] B)
    (s : B →ₗ[ℤ] A) (t : C →ₗ[ℤ] B) (k : ℕ) (x : B)
    (h0 : e 0 (s x) = x)
    (h : ∀ i, i < k → e (i+1) (s x) = t (d i x)) :
    alt e (k+1) (s x) = x - t (alt d k x) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [alt_step e (k+1), ih (fun i hi => h i (by omega)), h k (by omega),
        alt_step d k, map_add, map_smul, sign_next, neg_smul]
    abel

end Alternating

namespace Sim

variable {A B : Sim}

def Hom.alt (f : ℕ → Hom A B) (k : ℕ) : Hom A B where
  app n := Chain.alt (fun i => (f i).app n) k
  nat n i hi x := by
    rw [alt_apply, map_alt, alt_apply]
    exact alt_congr fun j _ => (f j).nat n i hi x

/-- An augmented double complex presented by horizontal faces.
The horizontal insertion is a linear map in each vertical degree. -/
structure SplitRows (A : Sim) (X : ℕ → Sim) where
  a : Hom (X 0) A
  h : ∀ p, ℕ → Hom (X (p+1)) (X p)
  ins : ∀ p n, (X p).X n →ₗ[ℤ] (X (p+1)).X n
  epi : ∀ n, Function.Surjective (a.app n)
  join : ∀ n x, a.app n ((h 0 0).app n x) = a.app n ((h 0 1).app n x)
  dd : ∀ p i j, i ≤ j → j ≤ p+1 → ∀ n x,
    (h p i).app n ((h (p+1) (j+1)).app n x) = (h p j).app n ((h (p+1) i).app n x)
  head : ∀ p n x, (h p 0).app n (ins p n x) = x
  edge : ∀ n x, a.app n x = 0 → (h 0 1).app n (ins 0 n x) = 0
  next : ∀ p i, i ≤ p+1 → ∀ n x,
    (h (p+1) (i+1)).app n (ins (p+1) n x) = ins p n ((h p i).app n x)

namespace SplitRows
variable {X : ℕ → Sim} (R : SplitRows A X)

def diff (p : ℕ) : Hom (X (p+1)) (X p) := Hom.alt (R.h p) (p+2)

lemma start (n : ℕ) (x : (X 1).X n) : R.a.app n ((R.diff 0).app n x) = 0 := by
  change R.a.app n (alt (fun i => (R.h 0 i).app n) 2 x) = 0
  rw [alt_step, alt_one, pow_one, neg_one_zsmul, ← sub_eq_add_neg, map_sub, R.join, sub_self]

lemma sq (p n : ℕ) (x : (X (p+2)).X n) :
    (R.diff p).app n ((R.diff (p+1)).app n x) = 0 :=
  alt_sq (fun i => (R.h p i).app n) (fun i => (R.h (p+1) i).app n) (p+2)
    (fun i j hij hj => R.dd p i j hij (by omega) n) x

lemma image (p n : ℕ) (x : (X (p+1)).X n) :
    (R.diff p).app n x ∈ Resolution.hor R.a R.diff p n := by
  cases p with
  | zero => exact R.start n x
  | succ p => exact R.sq p n x

lemma fill (p n : ℕ) (x : (X p).X n) (h : x ∈ Resolution.hor R.a R.diff p n) :
    (R.diff p).app n (R.ins p n x) = x := by
  cases p with
  | zero =>
    change alt (fun i => (R.h 0 i).app n) 2 (R.ins 0 n x) = x
    rw [alt_step, alt_one, R.head, R.edge n x h, smul_zero, add_zero]
  | succ p =>
    have e := alt_insert (fun i => (R.h p i).app n) (fun i => (R.h (p+1) i).app n)
      (R.ins (p+1) n) (R.ins p n) (p+2) x (R.head _ _ _)
      (fun i hi => R.next p i (by omega) n x)
    change alt (fun i => (R.h p i).app n) (p+2) x = 0 at h
    rw [h, map_zero, sub_zero] at e
    exact e

include R
/-- Horizontal exactness plus vertical vanishing. -/
lemma vanish (m : ℕ) (v : ∀ p, (X p).Vanish m) : A.Vanish m := by
  apply Resolution.vanish R.a R.diff (fun _ _ => ⊤) m
  · intro _ _ _ _; exact Submodule.mem_top
  · intro n _ x
    obtain ⟨y, hy⟩ := R.epi n x
    exact ⟨y, Submodule.mem_top, hy⟩
  · intro p n x _; exact ⟨Submodule.mem_top, R.image p n x⟩
  · intro p n _ x hx; exact ⟨R.ins p n x, Submodule.mem_top, R.fill p n x hx.2⟩
  · intro p n hn
    rw [exactIn_top]
    exact v p n (by omega)

/-- Project to another row complex. Every horizontal cycle in the
kernel can be lifted by first lifting in the full row, then correcting
the image by a horizontal boundary one step further. -/
theorem vanish_ker (m : ℕ) (Y : ℕ → Sim)
    (π : ∀ p n, (X p).X n →ₗ[ℤ] (Y n).X p)
    (epi : ∀ p n, Function.Surjective (π p n))
    (nat : ∀ p n x, π p n ((R.diff p).app n x) = (Y n).bd p (π (p+1) n x))
    (stable : ∀ p n x, π p (n+1) x = 0 → π p n ((X p).bd n x) = 0)
    (row : ∀ n, (Y n).Vanish m)
    (col : ∀ p n, (X p).ExactIn (fun k => LinearMap.ker (π p k)) n) :
    A.Vanish m := by
  apply Resolution.vanish R.a R.diff (fun p n => LinearMap.ker (π p n)) m
  · exact stable
  · intro n hn x
    obtain ⟨y, rfl⟩ := R.epi n x
    obtain ⟨z, hz⟩ := row n 0 (by omega) (π 0 n y) trivial
    obtain ⟨v, rfl⟩ := epi _ _ z
    refine ⟨y - (R.diff 0).app n v, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, nat, hz, sub_self]
    · rw [map_sub, R.start, sub_zero]
  · intro p n x hx
    refine ⟨?_, R.image p n x⟩
    change π p n ((R.diff p).app n x) = 0
    rw [nat, LinearMap.mem_ker.mp hx, map_zero]
  · intro p n hn x hx
    let y := R.ins p n x
    have hy : (R.diff p).app n y = x := R.fill p n x hx.2
    have hc : (Y n).Cycle (p+1) (π (p+1) n y) := by
      rw [cycle_succ, ← nat, hy]
      exact hx.1
    obtain ⟨z, hz⟩ := row n (p+1) (by omega) _ hc
    obtain ⟨v, rfl⟩ := epi _ _ z
    refine ⟨y - (R.diff (p+1)).app n v, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, nat, hz, sub_self]
    · rw [map_sub, R.sq, sub_zero, hy]
  · exact fun p n _ => col p n

end SplitRows
end Sim
end
end XG.Chain
