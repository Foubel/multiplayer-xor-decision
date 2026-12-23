import CostBuildFold

/-!
Le comparateur de deux mots confronte leurs longueurs et compte les
désaccords aux positions du premier. Si le second mot est trop court,
la lecture au-delà de sa fin suit la convention de la machine.
-/
namespace XG.RatPoly.Build
open Bits

section Semantics
variable {n : ℕ}

def peek (x : List (Fin n)) (i : ℕ) : ℕ := (x[i]?.map Fin.val).getD 0

theorem peek_of_lt (x : List (Fin n)) (i : ℕ) (hi : i < x.length) :
    peek x i = x[i].val := by
  simp [peek,hi]

theorem peek_lt {w : ℕ} (x : List (Fin n)) (i : ℕ)
    (hx : ∀ a ∈ x, a.val < 2 ^ w) : peek x i < 2 ^ w := by
  by_cases h : i < x.length
  · rw [peek_of_lt _ _ h]
    exact hx _ (List.getElem_mem _)
  · simp [peek,List.getElem?_eq_none (Nat.le_of_not_gt h)]

def mismatch (x y : List (Fin n)) (i : Fin x.length) : ℕ :=
  if (x.get i).val = peek y i.val then 0 else 1

theorem mismatch_le (x y : List (Fin n)) :
    (List.ofFn (mismatch x y)).sum ≤ x.length := by
  refine (List.sum_le_length_nsmul _ 1 ?_).trans_eq ?_
  · intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    unfold mismatch
    split <;> decide
  · simp

theorem mismatch_zero_iff (x y : List (Fin n)) (h : x.length = y.length) :
    (List.ofFn (mismatch x y)).sum = 0 ↔ x = y := by
  rw [List.sum_eq_zero_iff]
  constructor
  · intro H
    apply List.ext_getElem h
    intro i hi hj
    have H' := H (mismatch x y ⟨i,hi⟩) (List.mem_ofFn.mpr ⟨_,rfl⟩)
    simpa [mismatch,peek_of_lt _ _ hj,Fin.val_inj] using H'
  · rintro rfl a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    simp [mismatch,peek_of_lt _ _ i.isLt]

end Semantics

variable {ι : Type} {g : Env ι} {n : ι → ℕ}

def readAt (x : ∀ i, List (Fin (n i))) (j : ι → ℕ) (hj : ∀ i, j i ≤ g.w i)
    (cx : C g (fun i => encL encF (x i))) (cj : C g (fun i => D.n (j i))) :
    C g (fun i => D.n (peek (x i) (j i))) := by
  refine ⟨.idx cx.code cj.code,fun i => ?_⟩
  simp only [P.run,cx.spec,cj.spec,D.num,encL,D.arr,min_eq_left (hj i),List.getElem?_map,peek]
  cases (x i)[j i]? <;> rfl

def eqNat {x y : ι → ℕ} (cx : C g (fun i => D.n (x i)))
    (cy : C g (fun i => D.n (y i))) (hx : ∀ i, x i < 2 ^ g.w i)
    (hy : ∀ i, y i < 2 ^ g.w i) :
    C g (fun i => D.n (if x i = y i then 1 else 0)) := by
  refine C.bin .eq cx cy hx hy ?_
  intro i
  apply small
  simp only [Op.eval]
  split <;> exact le_trans (by decide) (g.ok _)

def countDiff (x y : ∀ i, List (Fin (n i))) (hx : ∀ i, (x i).length ≤ g.w i)
    (vx : ∀ i, ∀ a ∈ x i, a.val < 2 ^ g.w i) (vy : ∀ i, ∀ a ∈ y i, a.val < 2 ^ g.w i)
    (cx : C g (fun i => encL encF (x i))) (cy : C g (fun i => encL encF (y i))) :
    C g (fun i => D.n (List.ofFn (mismatch (x i) (y i))).sum) := by
  let L i := List.ofFn (mismatch (x i) (y i))
  refine sumNat L (by intro i; simpa [L] using hx i)
    (fun i => (mismatch_le _ _).trans (hx i)) ?_
  suffices c : C g (fun i => D.a (List.ofFn fun j => D.n (mismatch (x i) (y i) j))) from
    c.congr fun _ => by simp [L,encL,List.map_ofFn,Function.comp_def]
  refine C.tab (fun i => (x i).length) (fun i j => D.n (mismatch (x i) (y i) j))
    hx (len (fun _ => encF) x hx cx) ?_
  intro κ h e r j cj
  have H (b : κ) := (hx (e b)).trans_eq (r.eq b)
  let a := get (fun _ => encF) (fun b => x (e b)) j H (cx.wk r) cj
  let b := readAt (fun b => y (e b)) (fun b => (j b).val)
    (fun b => (j b).isLt.le.trans (H b)) (cy.wk r) cj
  let c := eqNat (x := fun b => ((x (e b)).get (j b)).val) a b
    (fun l => by rw [← r.eq]; exact vx _ _ (List.get_mem _ _))
    (fun l => by rw [← r.eq]; exact peek_lt _ _ (vy _))
  exact (C.sel c (C.one h) (C.zero h)).congr fun l => by
    unfold mismatch
    split <;> simp_all only [ite_true,ite_false,one_ne_zero]

def eqWords (x y : ∀ i, List (Fin (n i))) (hx : ∀ i, (x i).length ≤ g.w i)
    (hy : ∀ i, (y i).length ≤ g.w i)
    (vx : ∀ i, ∀ a ∈ x i, a.val < 2 ^ g.w i) (vy : ∀ i, ∀ a ∈ y i, a.val < 2 ^ g.w i)
    (cx : C g (fun i => encL encF (x i))) (cy : C g (fun i => encL encF (y i))) :
    C g (fun i => D.n (if x i = y i then 1 else 0)) := by
  let c := eqNat (len (fun _ => encF) x hx cx) (len (fun _ => encF) y hy cy)
    (fun i => small (hx i)) (fun i => small (hy i))
  let t := eqNat (countDiff x y hx vx vy cx cy) (C.zero g)
    (fun i => small ((mismatch_le _ _).trans (hx i))) (fun _ => Nat.two_pow_pos _)
  exact (C.sel c (C.zero g) t).congr fun i => by
    by_cases h : (x i).length = (y i).length
    · rw [ite_eq_left h]
      simp [mismatch_zero_iff _ _ h]
    · have h' : x i ≠ y i := fun e => h (congrArg List.length e)
      simp [h,h']

#print axioms eqWords
end XG.RatPoly.Build
