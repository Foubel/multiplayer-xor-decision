import CostBuildBasic

/-!
Les invariants de boucle sont exprimés directement en fonction du préfixe
déjà parcouru. Une itération manipule uniquement l'encodage de l'accumulateur.
-/
namespace XG.RatPoly.Build
open Bits
variable {ι : Type} {g : Env ι} {A : ι → Type}

private theorem snoc_id {X : Type} (l : List X) :
    l.foldl (fun u x => u ++ [x]) [] = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => simp [List.foldl_append,ih]

def scan (a : (i : ι) → A i → D) (b : (i : ι) → List (A i) → D)
    (L : ∀ i, List (A i)) (hl : ∀ i, (L i).length ≤ g.w i)
    (cl : C g (fun i => encL (a i) (L i))) (cz : C g (fun i => b i []))
    (step : ∀ {κ : Type} {h : Env κ} (e : κ → ι), Shift g h e →
      ∀ (u : ∀ j, List (A (e j))) (x : ∀ j, A (e j)),
      (∀ j, List.IsPrefix (u j ++ [x j]) (L (e j))) →
      C h (fun j => b (e j) (u j)) → C h (fun j => a (e j) (x j)) →
      C h (fun j => b (e j) (u j ++ [x j]))) :
    C g (fun i => b i (L i)) := by
  let c := C.foldL a b L (fun _ => []) (fun _ u x => u ++ [x]) hl cl cz
    (fun e r u x hu cu cx => by
      simp only [snoc_id] at cu ⊢
      exact step e r u x hu cu cx)
  exact c.congr fun _ => by rw [snoc_id]

def sumNat (L : ι → List ℕ) (hl : ∀ i, (L i).length ≤ g.w i)
    (hs : ∀ i, (L i).sum ≤ g.w i) (cl : C g (fun i => encL D.n (L i))) :
    C g (fun i => D.n (L i).sum) := by
  refine scan (fun _ => D.n) (fun _ l => D.n l.sum) L hl cl (C.zero g) ?_
  intro κ h e r u x hu cu cx
  have H : ∀ j, (u j).sum + x j ≤ h.w j := by
    intro j
    have H := (hu j).sublist.sum_le_sum (fun _ _ => Nat.zero_le _)
    simpa using (H.trans (hs _)).trans_eq (r.eq j)
  exact (C.nadd cu cx H).congr fun _ => by simp

def prodNat (L : ι → List ℕ) (hl : ∀ i, (L i).length ≤ g.w i)
    (hp : ∀ i, ∀ x ∈ L i, 1 ≤ x) (hb : ∀ i, (L i).prod < 2 ^ g.w i)
    (cl : C g (fun i => encL D.n (L i))) :
    C g (fun i => D.n (L i).prod) := by
  refine scan (fun _ => D.n) (fun _ l => D.n l.prod) L hl cl (C.one g) ?_
  intro κ h e r u x hu cu cx
  have H (j : κ) {v : List ℕ} (hv : v.Sublist (L (e j))) : v.prod < 2 ^ h.w j := by
    rw [← r.eq]
    exact (hv.prod_le_prod (hp _)).trans_lt (hb _)
  have h₁ (j : κ) : (u j).prod < 2 ^ h.w j :=
    H j ((List.prefix_append _ [x j]).trans (hu j)).sublist
  have h₂ (j : κ) : x j < 2 ^ h.w j := by
    have H' : x j ∈ L (e j) := (hu j).sublist.subset (by simp)
    simpa using H j (List.singleton_sublist.mpr H')
  have h₃ (j : κ) : (u j).prod * x j < 2 ^ h.w j := by
    simpa using H j (hu j).sublist
  exact (C.bin .mul cu cx h₁ h₂ h₃).congr fun _ => by simp [Op.eval]

def reverse (a : (i : ι) → A i → D) (L : ∀ i, List (A i))
    (hl : ∀ i, (L i).length ≤ g.w i) (cl : C g (fun i => encL (a i) (L i))) :
    C g (fun i => encL (a i) (L i).reverse) := by
  refine scan a (fun i l => encL (a i) l.reverse) L hl cl (blank g) ?_
  intro κ h e r u x hu cu cx
  have H (j : κ) : (u j).reverse.length ≤ h.w j := by
    rw [List.length_reverse,← r.eq]
    exact ((List.prefix_append _ _).trans (hu j)).length_le.trans (hl _)
  exact (cons (fun j => a (e j)) (fun j => (u j).reverse) x H cx cu).congr fun _ =>
    by simp

def filter (a : (i : ι) → A i → D) (L : ∀ i, List (A i))
    (p : (i : ι) → A i → Bool) (hl : ∀ i, (L i).length ≤ g.w i)
    (cl : C g (fun i => encL (a i) (L i)))
    (test : ∀ {κ : Type} {h : Env κ} (e : κ → ι), Shift g h e →
      ∀ (x : ∀ j, A (e j)), (∀ j, x j ∈ L (e j)) →
      C h (fun j => a (e j) (x j)) →
      C h (fun j => D.n (if p (e j) (x j) then 1 else 0))) :
    C g (fun i => encL (a i) ((L i).filter (p i))) := by
  refine scan a (fun i l => encL (a i) (l.filter (p i))) L hl cl (blank g) ?_
  intro κ h e r u x hu cu cx
  have H (j : κ) : ((u j).filter (p (e j))).length ≤ h.w j := by
    rw [← r.eq]
    exact (List.length_filter_le _ _).trans
      (((List.prefix_append _ _).trans (hu j)).length_le.trans (hl _))
  let t := test e r x (fun j => (hu j).sublist.subset (by simp)) cx
  let c := C.catL (fun j => a (e j)) (fun j => (u j).filter (p (e j))) (fun j => [x j])
    H (fun j => (by decide : 1 ≤ 8).trans (h.ok j)) cu (C.single cx)
  exact (C.sel t cu c).congr fun j => by
    cases hp : p (e j) (x j) <;> simp [hp]

#print axioms scan
#print axioms prodNat
#print axioms filter
end XG.RatPoly.Build
