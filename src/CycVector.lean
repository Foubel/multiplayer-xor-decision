import CycDef
import CostBuild

/-! Computing the target sum of every column modulo the input modulus.
One RAM program works at all admissible moduli and widths. -/
namespace XG.Cyclic.Build
open Bits RatPoly RatPoly.Build
variable {ι : Type} {g : Env ι} {m : ι → ℕ} {k s : ℕ}

def total (r d : ι → ℕ) [∀ i, NeZero (r i)] (t : ∀ i, Targets (m i) (r i)) (x : ∀ i, List (Fin (m i)))
    (hm : ∀ i, m i ≤ g.w i) (hx : ∀ i, (x i).length ≤ g.w i)
    (hr : ∀ i, r i < 2 ^ d i) (hd : ∀ i, 2 * d i + 2 ≤ g.w i)
    (cr : C g (fun i => D.n (r i))) (ct : C g (fun i => encV (t i))) (cx : C g (fun i => encL encF (x i))) :
    C g (fun i => D.n ((x i).map (t i)).sum.val) := by
  let f (i : ι) : ZMod (r i) → D := fun z => D.n z.val
  let L i := (x i).map (t i)
  let c : C g (fun i => encL (f i) (L i)) :=
    C.mapL (fun _ => encF) f x t hx cx fun e r j _ cj =>
      C.getV (fun b => t (e b)) j (fun b => (hm _).trans_eq (r.eq b)) (ct.wk r) cj
  let z : C g (fun i => f i 0) := (C.zero g).congr fun _ => by simp [f]

  let a : C g (fun i => f i ((L i).foldl (· + ·) 0)) := by
    refine C.foldL f f L (fun _ => 0) (fun _ => (· + ·))
      (by intro i; simpa [L] using hx i) c z ?_
    intro κ h e w u v _ cu cv
    exact C.zadd (fun j => r (e j)) (fun j => d (e j)) (fun j => (u j).foldl (· + ·) 0) v
      (fun j => hr (e j)) (fun j => (hd (e j)).trans_eq (w.eq j)) (cr.wk w) cu cv
  exact a.congr fun _ => by simp [L,f,fold_add]

def vector (p : Params g k s m) (r d : ι → ℕ) [∀ i, NeZero (r i)]
    (t : ∀ i, Targets (m i) (r i)) (hr : ∀ i, r i < 2 ^ d i) (hd : ∀ i, 2*d i+2 ≤ g.w i)
    (cr : C g (fun i => D.n (r i))) (ct : C g (fun i => encV (t i))) :
    C g (fun i => encV (Cyclic.labels k s (t i))) := by
  refine C.share (columns p) ?_
  intro κ h e a cl
  refine onCols (p.wk a) cl (fun i j => D.n (Cyclic.labels k s (t (e i)) j).val) ?_
  intro σ H u z x cx
  let p' := (p.wk a).wk z
  exact total (fun j => r (e (u j))) (fun j => d (e (u j)))
    (fun j => t (e (u j))) (fun j => (cols k (m (e (u j))) s).get (x j))
    p'.hm (fun j => (length_col _).trans (p'.hd j)) (fun j => hr _)
    (fun j => ((hd _).trans_eq (a.eq (u j))).trans_eq (z.eq j))
    ((cr.wk a).wk z) ((ct.wk a).wk z) cx

#print axioms vector
end XG.Cyclic.Build
