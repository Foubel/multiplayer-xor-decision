import CostBuildWeight
import CostBuildVector

/-!
Le programme `matrix` partage l'énumération des mots avant ses deux
tabulations. L'indice des équations vient en premier, celui des variables
en second. Les programmes `size` et `vector` ont la même convention.
-/
namespace XG.RatPoly.Build
open Bits
variable {ι : Type} {g : Env ι} {m n : ι → ℕ} {k s : ℕ}

def matrix (p : Params g k s m) (q : ∀ i, Table k (m i) (n i))
    (hq : ∀ i j e, (q i j e).val < 2 ^ g.w i) (cq : C g (fun i => encQ (q i))) :
    C g (fun i => encG (q i) s) := by
  refine C.share (columns p) ?_
  intro κ h e r cl
  refine onCols (p.wk r) cl (fun b i =>
    D.a (List.ofFn fun j => D.n (gram (q (e b)) s j i).natAbs)) ?_
  intro σ H u z i ci
  let p' := (p.wk r).wk z
  refine onCols p' (cl.wk z) (fun b j => D.n (gram (q (e (u b))) s j (i b)).natAbs) ?_
  intro τ G v a j cj
  let f (b : τ) := e (u (v b))
  have hq' (b : τ) (l : Fin k) (t : Fin (m (f b))) : (q (f b) l t).val < 2 ^ G.w b := by
    rw [← a.eq, ← z.eq, ← r.eq]
    exact hq _ _ _
  let c := weightProgram (p'.wk a) (fun b => q (f b)) hq' (((cq.wk r).wk z).wk a)
    (fun b => (cols k (m (f b)) s).get (j b))
    (fun b => (cols k (m (f b)) s).get (i (v b)))
    (fun _ => length_col _) (fun _ => length_col _) cj (ci.wk a)
  exact c.congr fun _ => by rw [gram,Int.natAbs_natCast]

#print axioms size
#print axioms vector
#print axioms matrix
end XG.RatPoly.Build
