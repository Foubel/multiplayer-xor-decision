import CostBuildFold
import CostBuildWords

/-!
Les sous-séquences sont ajoutées par position, sans dédoublonnage.
Le parcours de droite à gauche reproduit l'ordre de `List.sublists'`.
-/
namespace XG.RatPoly.Build
open Bits
variable {ι : Type} {g : Env ι} {A : ι → Type}

def subsequences (a : (i : ι) → A i → D) (L : ∀ i, List (A i))
    (hl : ∀ i, (L i).length ≤ g.w i) (hs : ∀ i, 2^(L i).length ≤ g.w i)
    (cl : C g (fun i => encL (a i) (L i))) :
    C g (fun i => encL (encL (a i)) (L i).sublists') := by
  let R i := (L i).reverse
  let b (i : ι) (u : List (A i)) := encL (encL (a i)) u.reverse.sublists'
  let c : C g (fun i => b i (R i)) := by
    refine scan a b R (by intro i; simpa [R] using hl i)
      (reverse a L hl cl) (C.single (blank g)) ?_
    intro κ h e r u x hu cu cx
    let V (j : κ) := (u j).reverse.sublists'
    have hlen (j : κ) : (u j).reverse.length ≤ (L (e j)).length := by
      simpa [R] using ((List.prefix_append _ _).trans (hu j)).length_le
    have hv (j : κ) : (V j).length ≤ h.w j := by
      rw [← r.eq]
      unfold V
      rw [List.length_sublists']
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (hlen j)).trans (hs _)
    have hi (j : κ) : ∀ t ∈ V j, t.length ≤ h.w j := by
      intro t ht
      rw [← r.eq]
      exact (List.mem_sublists'.mp ht).length_le.trans ((hlen j).trans (hl _))
    let ck := prepend (fun j => a (e j)) V x hv hi cx cu
    let cq := C.catL (fun j => encL (a (e j))) V (fun j => (V j).map (List.cons (x j)))
      hv (by intro j; simpa using hv j) cu ck
    exact cq.congr fun _ => by simp [V,b,List.sublists'_cons]
  exact c.congr fun _ => by simp [b,R]

def shortList (a : (i : ι) → A i → D) (L : ∀ i, List (A i))
    (s : ℕ) (hs : ∀ i, s ≤ g.w i) (hl : ∀ i, (L i).length ≤ g.w i)
    (ht : ∀ i, 2^(L i).length ≤ g.w i) (cl : C g (fun i => encL (a i) (L i))) :
    C g (fun i => encL (encL (a i)) (short s (L i))) := by
  refine filter (fun i => encL (a i)) (fun i => (L i).sublists')
    (fun _ x => decide (x.length ≤ s)) (by intro i; simpa using ht i)
    (subsequences a L hl ht cl) ?_
  intro κ h e r x hx cx
  have H (j : κ) : (x j).length ≤ h.w j :=
    ((List.mem_sublists'.mp (hx j)).length_le.trans (hl _)).trans_eq (r.eq j)
  let c := len (fun j => a (e j)) x H cx
  let k := lit s hs
  have hb (j : κ) : Op.le.eval (x j).length s 0 < 2 ^ h.w j := by
    apply small
    simp only [Op.eval]
    split <;> exact le_trans (by decide) (h.ok _)
  let t := C.bin .le c (k.wk r) (fun j => small (H j))
    (fun j => small ((hs _).trans_eq (r.eq j))) hb
  exact t.congr fun _ => by simp [Op.eval]

#print axioms shortList
end XG.RatPoly.Build
