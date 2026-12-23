import CostBuildBasic

/-!
Le paramètre de profondeur est fixé à la construction du programme.
À chaque niveau on partage le tableau des mots de profondeur inférieure.
-/
namespace XG.RatPoly.Build
open Bits
variable {ι : Type} {g : Env ι} {m : ι → ℕ} {k s : ℕ}

def prepend {A : ι → Type} (a : (i : ι) → A i → D) (L : ∀ i, List (List (A i)))
    (x : ∀ i, A i) (hl : ∀ i, (L i).length ≤ g.w i)
    (hi : ∀ i, ∀ t ∈ L i, t.length ≤ g.w i) (cx : C g (fun i => a i (x i)))
    (cl : C g (fun i => encL (encL (a i)) (L i))) :
    C g (fun i => encL (encL (a i)) ((L i).map (List.cons (x i)))) := by
  refine C.mapL (fun i => encL (a i)) (fun i => encL (a i)) L
    (fun i => List.cons (x i)) hl cl ?_
  intro κ h e r t ht ct
  exact cons (fun j => a (e j)) t (fun j => x (e j))
    (fun j => (hi _ _ (ht j)).trans_eq (r.eq j)) (cx.wk r) ct

private def extend (p : Params g k s m) (d : ℕ) (hd : d+1 ≤ colDepth k s)
    (cl : C g (fun i => encL (encL encF) (words (m i) d))) :
    C g (fun i => encL (encL encF) (words (m i) (d+1))) := by
  have hd' := (Nat.le_succ d).trans hd
  let row (i : ι) (x : Fin (m i)) := (words (m i) d).map (List.cons x)
  let rows (i : ι) := (List.finRange (m i)).map (row i)
  let tail (i : ι) := (List.finRange (m i)).flatMap (row i)
  have hr : ∀ i, (List.finRange (m i)).length ≤ g.w i := by
    intro i
    simpa using p.hm i
  have hc : ∀ i, (rows i).length ≤ g.w i := by
    intro i
    simpa [rows] using p.hm i
  have hi : ∀ i, ∀ t ∈ rows i, t.length ≤ g.w i := by
    intro i t ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
    simpa [row] using p.hwords hd' i
  have hl : ∀ i, (tail i).length ≤ g.w i := by
    intro i
    exact (Nat.le_succ _).trans (p.hwords hd i)
  let cr : C g (fun i => encL (encL (encL encF)) (rows i)) := by
    refine C.mapL (fun _ => encF) (fun _ => encL (encL encF))
      (fun i => List.finRange (m i)) row hr (finRange p.hm p.cm) ?_
    intro κ h e r x _ cx
    let p' := p.wk r
    exact prepend (fun _ => encF) (fun j => words (m (e j)) d) x (p'.hwords hd')
      (fun j _ ht => (words_mem.mp ht).trans (hd'.trans (p'.hd j))) cx (cl.wk r)
  let ct : C g (fun i => encL (encL encF) (tail i)) :=
    (C.flatL (fun _ => encL encF) rows hc hi cr).congr fun _ =>
      by simp [rows,tail,List.flatMap_def]
  exact cons (fun _ => encL encF) tail (fun _ => []) hl (blank g) ct

def wordList (p : Params g k s m) (d : ℕ) (hd : d ≤ colDepth k s) :
    C g (fun i => encL (encL encF) (words (m i) d)) := by
  induction d with
  | zero => exact C.single (blank g)
  | succ d ih =>
    exact C.share (ih ((Nat.le_succ d).trans hd)) fun _ r cl =>
      extend (p.wk r) d hd cl

def columns (p : Params g k s m) :
    C g (fun i => encL (encL encF) (cols k (m i) s)) :=
  wordList p (colDepth k s) le_rfl

def size (p : Params g k s m) : C g (fun i => D.n (cols k (m i) s).length) :=
  len (fun _ => encL encF) (fun i => cols k (m i) s) p.hcols (columns p)

#print axioms size
end XG.RatPoly.Build
