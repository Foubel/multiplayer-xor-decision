import CostBuildDef

/-! Accès aux listes et bornes de largeur du programme de construction. -/
namespace XG.RatPoly.Build
open Bits
variable {ι κ : Type} {g : Env ι} {h : Env κ} {m : ι → ℕ} {k s : ℕ}

namespace Params

variable (p : Params g k s m)

def wk {e : κ → ι} (r : Shift g h e) :
    Params h k s (fun j => m (e j)) where
  hsize j := (p.hsize (e j)).trans_eq (r.eq j)
  hcap j := (p.hcap (e j)).trans_eq (r.eq j)
  cm := p.cm.wk r

include p

theorem hm (i : ι) : m i ≤ g.w i :=
  (Nat.le_succ (m i)).trans ((Nat.le_self_pow (n := colDepth k s)
    (Nat.succ_ne_zero _) _).trans (p.hsize i))

theorem hk (i : ι) : k ≤ g.w i := by
  have H := p.hcap i
  unfold cap at H
  generalize 2 ^ (colDepth k s + colDepth k s) = c at H
  omega

theorem hs (i : ι) : s ≤ g.w i := by
  have H := p.hcap i
  unfold cap at H
  generalize 2 ^ (colDepth k s + colDepth k s) = c at H
  omega

theorem hbits (i : ι) : bits k s < g.w i := by
  have H := p.hcap i
  unfold cap at H
  generalize 2 ^ (colDepth k s + colDepth k s) = c at H
  omega

theorem hcount (i : ι) : 2^(colDepth k s + colDepth k s) ≤ g.w i := by
  have H := p.hcap i
  unfold cap at H
  omega

theorem hsub (i : ι) : 2^(colDepth k s) ≤ g.w i :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)).trans (p.hcount i)

theorem hd (i : ι) : colDepth k s ≤ g.w i :=
  Nat.lt_two_pow_self.le.trans (p.hsub i)

theorem hwords {d : ℕ} (hd : d ≤ colDepth k s) (i : ι) :
    (words (m i) d).length ≤ g.w i :=
  (length_words _ _).trans ((Nat.pow_le_pow_right (Nat.succ_pos _) hd).trans (p.hsize i))

theorem hcols (i : ι) : (cols k (m i) s).length ≤ g.w i :=
  p.hwords le_rfl i

end Params

def encF {r : ℕ} (x : Fin r) : D := .n x.val

def blank (g : Env ι) : C g (fun _ => D.a []) :=
  ⟨.tab .zero .zero,fun _ => by simp [P.run,D.num]⟩

def lit (a : ℕ) (ha : ∀ i, a ≤ g.w i) : C g (fun _ => D.n a) := by
  induction a with
  | zero => exact C.zero g
  | succ a ih =>
    exact C.nadd (ih fun i => Nat.le_of_succ_le (ha i)) (C.one g) ha

variable {A : ι → Type} (a : (i : ι) → A i → D) (L : ∀ i, List (A i))

def len (hl : ∀ i, (L i).length ≤ g.w i) (cl : C g (fun i => encL (a i) (L i))) :
    C g (fun i => D.n (L i).length) :=
  ⟨.len cl.code,fun i => by simp [P.run,cl.spec,encL,D.arr,min_eq_left (hl i)]⟩

def get (x : ∀ i, Fin (L i).length) (hl : ∀ i, (L i).length ≤ g.w i)
    (cl : C g (fun i => encL (a i) (L i))) (cx : C g (fun i => D.n (x i).val)) :
    C g (fun i => a i ((L i).get (x i))) :=
  ⟨.idx cl.code cx.code, fun i => by
    have H := (x i).isLt.le.trans (hl i)
    simp [P.run,cl.spec,cx.spec,encL,D.arr,D.num,min_eq_left H,(x i).isLt]⟩

def cons (x : ∀ i, A i) (hl : ∀ i, (L i).length ≤ g.w i)
    (cx : C g (fun i => a i (x i))) (cl : C g (fun i => encL (a i) (L i))) :
    C g (fun i => encL (a i) (x i :: L i)) :=
  C.catL a (fun i => [x i]) L (fun i => (by decide : 1 ≤ 8).trans (g.ok i))
    hl (C.single cx) cl

def finRange (hm : ∀ i, m i ≤ g.w i) (cm : C g (fun i => D.n (m i))) :
    C g (fun i => encL encF (List.finRange (m i))) :=
  (C.tab m (fun _ => encF) hm cm (fun _ _ _ cx => cx)).congr fun _ =>
    congrArg D.a List.ofFn_eq_map

#print axioms lit
end XG.RatPoly.Build
