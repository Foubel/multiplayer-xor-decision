import CostBuildCommon

/-! Un produit de comptes locaux calculés après lecture des lignes de la table. -/
namespace XG.RatPoly.Build
open Bits
variable {ι : Type} {g : Env ι} {m n : ι → ℕ} {k s : ℕ}

def translate (f : ∀ i, Fin (m i) → Fin (n i)) (x : ∀ i, List (Fin (m i)))
    (hm : ∀ i, m i ≤ g.w i) (hx : ∀ i, (x i).length ≤ g.w i)
    (cf : C g (fun i => D.a (List.ofFn fun e => D.n (f i e).val)))
    (cx : C g (fun i => encL encF (x i))) :
    C g (fun i => encL encF ((x i).map (f i))) := by
  refine C.mapL (fun _ => encF) (fun _ => encF) x f hx cx ?_
  intro κ h e r b _ cb
  exact C.getFn (fun j => m (e j)) (fun j a => D.n (f (e j) a).val) b
    (fun j => (hm _).trans_eq (r.eq j)) (cf.wk r) cb

def onRow (p : Params g k s m) (f : ∀ i, Fin (m i) → Fin (n i))
    (hf : ∀ i a, (f i a).val < 2 ^ g.w i)
    (cf : C g (fun i => D.a (List.ofFn fun e => D.n (f i e).val)))
    (x y : ∀ i, List (Fin (m i))) (hx : ∀ i, (x i).length ≤ colDepth k s)
    (hy : ∀ i, (y i).length ≤ colDepth k s)
    (cx : C g (fun i => encL encF (x i))) (cy : C g (fun i => encL encF (y i))) :
    C g (fun i => D.n (common s ((x i).map (f i)) ((y i).map (f i)))) := by
  have H (i : ι) (u : List (Fin (m i))) : ∀ b ∈ u.map (f i), b.val < 2 ^ g.w i := by
    intro b hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    exact hf i a
  exact commonProgram p (fun i => (x i).map (f i)) (fun i => (y i).map (f i))
    (by intro i; simpa using hx i) (by intro i; simpa using hy i) (fun i => H i _) (fun i => H i _)
    (translate f x p.hm (fun i => (hx i).trans (p.hd i)) cf cx)
    (translate f y p.hm (fun i => (hy i).trans (p.hd i)) cf cy)

def weightProgram (p : Params g k s m) (q : ∀ i, Table k (m i) (n i))
    (hq : ∀ i j e, (q i j e).val < 2 ^ g.w i) (cq : C g (fun i => encQ (q i)))
    (x y : ∀ i, List (Fin (m i))) (hx : ∀ i, (x i).length ≤ colDepth k s)
    (hy : ∀ i, (y i).length ≤ colDepth k s)
    (cx : C g (fun i => encL encF (x i))) (cy : C g (fun i => encL encF (y i))) :
    C g (fun i => D.n (weight (q i) s (x i) (y i))) := by
  let f (i : ι) (j : Fin k) := common s ((x i).map (q i j)) ((y i).map (q i j))
  let L (i : ι) := List.ofFn (f i)
  have hl (i : ι) : (L i).length ≤ g.w i := by simpa [L] using p.hk i
  have hp (i : ι) : ∀ b ∈ L i, 1 ≤ b := by
    intro b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    exact common_pos _ _ _
  have hb (i : ι) : (L i).prod < 2 ^ g.w i := by
    unfold L
    rw [List.prod_ofFn]
    exact (weight_le _ s _ _ (hx i) (hy i)).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (p.hbits i))
  let c : C g (fun i => D.a (List.ofFn fun j => D.n (f i j))) := by
    refine C.tab (fun _ => k) (fun i j => D.n (f i j)) p.hk (lit k p.hk) ?_
    intro κ h e r j cj
    let row := C.getFn (fun _ => k)
      (fun i a => D.a (List.ofFn fun b => D.n (q (e i) a b).val))
      j (p.wk r).hk (cq.wk r) cj
    exact onRow (p.wk r) (fun i => q (e i) (j i))
      (fun i a => by rw [← r.eq]; exact hq _ _ _) row
      (fun i => x (e i)) (fun i => y (e i)) (fun _ => hx _) (fun _ => hy _)
      (cx.wk r) (cy.wk r)
  let d : C g (fun i => encL D.n (L i)) :=
    c.congr fun _ => by simp [encL,L,List.map_ofFn,Function.comp_def]
  exact (prodNat L hl hp hb d).congr fun _ => by simp [L,f,weight,List.prod_ofFn]

#print axioms weightProgram
end XG.RatPoly.Build
