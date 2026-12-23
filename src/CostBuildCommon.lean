import CostBuildShort
import CostBuildEq

/-!
Le poids local est une somme de multiplicités. Les deux tableaux de
sous-séquences ont une taille bornée indépendamment du nombre de clauses.
-/
namespace XG.RatPoly.Build
open Bits
variable {ι : Type} {g : Env ι} {m n : ι → ℕ} {k s : ℕ}

def readable {r : ℕ} (w : ℕ) (u : List (Fin r)) : Prop :=
  u.length ≤ w ∧ ∀ a ∈ u, a.val < 2 ^ w

theorem readable_short {r w : ℕ} {x u : List (Fin r)}
    (hx : readable w x) (hu : u ∈ short s x) : readable w u := by
  have H := List.mem_sublists'.mp (List.mem_filter.mp hu).1
  exact ⟨H.length_le.trans hx.1,fun a ha => hx.2 a (H.subset ha)⟩

def occurrences (v : ∀ i, List (List (Fin (n i)))) (x : ∀ i, List (Fin (n i)))
    (hl : ∀ i, (v i).length ≤ g.w i) (hv : ∀ i, ∀ u ∈ v i, readable (g.w i) u)
    (hx : ∀ i, readable (g.w i) (x i))
    (cv : C g (fun i => encL (encL encF) (v i))) (cx : C g (fun i => encL encF (x i))) :
    C g (fun i => D.n ((v i).count (x i))) := by
  let f (i : ι) (u : List (Fin (n i))) := u == x i
  let c : C g (fun i => encL (encL encF) ((v i).filter (f i))) := by
    refine filter (fun _ => encL encF) v f hl cv ?_
    intro κ h e r u hu cu
    have H (j : κ) : readable (h.w j) (u j) := by
      rw [← r.eq]
      exact hv _ _ (hu j)
    have H' (j : κ) : readable (h.w j) (x (e j)) := by
      rw [← r.eq]
      exact hx _
    exact (eqWords u (fun j => x (e j)) (fun j => (H j).1) (fun j => (H' j).1)
      (fun j => (H j).2) (fun j => (H' j).2) cu (cx.wk r)).congr fun _ => by simp [f]
  exact (len (fun _ => encL encF) (fun i => (v i).filter (f i))
    (fun i => (List.length_filter_le _ _).trans (hl i)) c).congr fun _ =>
      by rw [List.count_eq_length_filter]

def countPairs (u v : ∀ i, List (List (Fin (n i))))
    (hu : ∀ i, (u i).length ≤ g.w i) (hv : ∀ i, (v i).length ≤ g.w i)
    (ru : ∀ i, ∀ x ∈ u i, readable (g.w i) x) (rv : ∀ i, ∀ y ∈ v i, readable (g.w i) y)
    (hs : ∀ i, ((u i).map fun x => (v i).count x).sum ≤ g.w i)
    (cu : C g (fun i => encL (encL encF) (u i))) (cv : C g (fun i => encL (encL encF) (v i))) :
    C g (fun i => D.n ((u i).map fun x => (v i).count x).sum) := by
  let f (i : ι) (x : List (Fin (n i))) := (v i).count x
  refine sumNat (fun i => (u i).map (f i)) (by intro i; simpa using hu i) hs ?_
  refine C.share cv ?_
  intro κ h e r c
  refine C.mapL (fun _ => encL encF) (fun _ => D.n) (fun j => u (e j))
    (fun j => f (e j)) (fun j => (hu _).trans_eq (r.eq j)) (cu.wk r) ?_
  intro σ H l z x hx cx
  have E (i : σ) := (r.eq (l i)).trans (z.eq i)
  exact occurrences (fun i => v (e (l i))) x (fun i => (hv _).trans_eq (E i))
    (fun i y hy => by rw [← E]; exact rv _ _ hy)
    (fun i => by rw [← E]; exact ru _ _ (hx i)) (c.wk z) cx

def commonProgram (p : Params g k s m) (x y : ∀ i, List (Fin (n i)))
    (hx : ∀ i, (x i).length ≤ colDepth k s) (hy : ∀ i, (y i).length ≤ colDepth k s)
    (vx : ∀ i, ∀ a ∈ x i, a.val < 2 ^ g.w i) (vy : ∀ i, ∀ a ∈ y i, a.val < 2 ^ g.w i)
    (cx : C g (fun i => encL encF (x i))) (cy : C g (fun i => encL encF (y i))) :
    C g (fun i => D.n (common s (x i) (y i))) := by
  have lx (i : ι) := (hx i).trans (p.hd i)
  have ly (i : ι) := (hy i).trans (p.hd i)
  have tx (i : ι) := (Nat.pow_le_pow_right (by decide : 0 < 2) (hx i)).trans (p.hsub i)
  have ty (i : ι) := (Nat.pow_le_pow_right (by decide : 0 < 2) (hy i)).trans (p.hsub i)
  exact countPairs (fun i => short s (x i)) (fun i => short s (y i))
    (fun i => (length_short _ _).trans (tx i)) (fun i => (length_short _ _).trans (ty i))
    (fun i _ hu => readable_short ⟨lx i,vx i⟩ hu) (fun i _ hu => readable_short ⟨ly i,vy i⟩ hu)
    (fun i => (common_le s _ _ (hx i) (hy i)).trans (p.hcount i))
    (shortList (fun _ => encF) x s p.hs lx tx cx) (shortList (fun _ => encF) y s p.hs ly ty cy)

#print axioms commonProgram
end XG.RatPoly.Build
