import CostBuildWords

/-! Programmation des tableaux indexés par les mots et du vecteur des parités. -/
namespace XG.RatPoly.Build
open Bits
variable {ι : Type} {g : Env ι} {m : ι → ℕ} {k s : ℕ}

def onCols (p : Params g k s m) (cl : C g (fun i => encL (encL encF) (cols k (m i) s)))
    (f : ∀ i, Ind k (m i) s → D)
    (step : ∀ {κ : Type} {h : Env κ} (e : κ → ι), Shift g h e →
      ∀ (x : ∀ j, Ind k (m (e j)) s),
      C h (fun j => encL encF ((cols k (m (e j)) s).get (x j))) →
      C h (fun j => f (e j) (x j))) :
    C g (fun i => D.a (List.ofFn (f i))) := by
  let L i := cols k (m i) s
  refine C.tab (fun i => (L i).length) f p.hcols (len (fun _ => encL encF) L p.hcols cl) ?_
  intro κ h e r x cx
  exact step e r x (get (fun _ => encL encF) (fun j => L (e j)) x
    (p.wk r).hcols (cl.wk r) cx)

def parity (t : ∀ i, Targets (m i)) (x : ∀ i, List (Fin (m i)))
    (hm : ∀ i, m i ≤ g.w i) (hx : ∀ i, (x i).length ≤ g.w i)
    (ct : C g (fun i => encV (t i))) (cx : C g (fun i => encL encF (x i))) :
    C g (fun i => D.n ((x i).map (t i)).sum.val) := by
  let f : ZMod 2 → D := fun z => D.n z.val
  let L i := (x i).map (t i)
  let c : C g (fun i => encL f (L i)) :=
    C.mapL (fun _ => encF) (fun _ => f) x t hx cx fun e r j _ cj =>
      C.getV (fun b => t (e b)) j (fun b => (hm _).trans_eq (r.eq b)) (ct.wk r) cj
  let z : C g (fun _ => f 0) := (C.zero g).congr fun _ => by simp [f]
  let two := lit 2 (fun i => (by decide : 2 ≤ 8).trans (g.ok i))
  let a : C g (fun i => f ((L i).foldl (· + ·) 0)) := by
    refine C.foldL (fun _ => f) (fun _ => f) L (fun _ => 0) (fun _ => (· + ·))
      (by intro i; simpa [L] using hx i) c z ?_
    intro κ h e r u v _ cu cv
    exact C.zadd (fun _ => 2) (fun _ => 2) (fun j => (u j).foldl (· + ·) 0) v
      (fun _ => by decide) (fun j => (by decide : 2*2+2 ≤ 8).trans (h.ok j)) (two.wk r) cu cv
  exact a.congr fun _ => by simp [L,f,fold_add]

def vector (p : Params g k s m) (t : ∀ i, Targets (m i)) (ct : C g (fun i => encV (t i))) :
    C g (fun i => encV (labels k s (t i))) := by
  refine C.share (columns p) ?_
  intro κ h e r cl
  refine onCols (p.wk r) cl (fun i j => D.n (labels k s (t (e i)) j).val) ?_
  intro σ H u z x cx
  let p' := (p.wk r).wk z
  exact parity (fun j => t (e (u j))) (fun j => (cols k (m (e (u j))) s).get (x j))
    p'.hm (fun j => (length_col _).trans (p'.hd j)) ((ct.wk r).wk z) cx

#print axioms vector
end XG.RatPoly.Build
