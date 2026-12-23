import ChainNerve

/-!
From a bar computation on constant groups to a statement on every
degreewise free connected simplicial abelian group. This argument works
for any group functor with abelian values. In particular no reducedness
of the functor is implicitly assumed.
-/

namespace XG.Chain
noncomputable section

namespace Nerve
open Bar

lemma face_square {M N P Q : Type} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [AddCommGroup Q] (p : M →ₗ[ℤ] N) (q : P →ₗ[ℤ] Q)
    (f : M →ₗ[ℤ] P) (k : LinearMap.ker p →ₗ[ℤ] LinearMap.ker q)
    (hk : ∀ x, f x.val = (k x).val) (t i : ℕ) (u : Cells p (t+1)) :
    f.prodMap (act k t) (face p t i u) =
      face q t i (f.prodMap (act k (t+1)) u) := by
  simp only [face_apply, LinearMap.prodMap_apply, cut_act, lead_act, map_add, hk]

variable {A B : Sim} (p : Sim.Map A B)

abbrev column (t : ℕ) := A.prod (p.ker.copies t)

def collapse : Sim.Hom (column p 0) B where
  app n := aug (p.app n)
  nat n i hi x := p.nat n i hi x.1

def side (t i : ℕ) : Sim.Hom (column p (t+1)) (column p t) where
  app n := face (p.app n) t i
  nat n j hj x := face_square (p.app (n+1)) (p.app n) (A.d n j) (p.ker.d n j)
    (p.inc.nat n j hj) t i x

variable (T : GFun)

abbrev col (t : ℕ) : Sim := T.apply (column p t).mul

variable (b : ∀ n, B.X n →ₗ[ℤ] A.X n) (hb : ∀ n x, p.app n (b n x) = x)

def rows : Sim.SplitRows (T.apply B.mul) (col p T) where
  a := T.onHom (collapse p).mul
  h t i := T.onHom (side p t i).mul
  ins t n := T.lin (M := Cells (p.app n) t) (N := Cells (p.app n) (t+1)) (ins (p.app n) (b n) (hb n) t)
  epi n x := ⟨T.lin (M := B.X n) (N := Cells (p.app n) 0) (sec (p.app n) (b n)) x,
    T.lin_retract (f := sec (p.app n) (b n)) (g := aug (p.app n)) (hb n) x⟩
  join n x := T.lin_pair (f := face (p.app n) 0 0) (h := face (p.app n) 0 1)
    (g := aug (p.app n)) (fun u =>
      (aug_face _ u 0).trans (aug_face _ u 1).symm) x
  dd t i j hi hj n x := T.lin_square (face_dd (p.app n) t i j hi hj) x
  head t n x := T.lin_retract (ins_first (p.app n) (b n) (hb n) t) x
  edge n x hx := (T.lin_square (ins_edge (p.app n) (b n) (hb n)) x).trans
    ((congrArg (T.lin (sec (p.app n) (b n))) hx).trans (map_zero _))
  next t i _ n x := T.lin_square (ins_next (p.app n) (b n) (hb n) t i) x

abbrev quot (n : ℕ) := T.apply (bar (p.ker.X n)).mul

def π (t n : ℕ) : (col p T t).X n →ₗ[ℤ] (quot p T n).X t :=
  (Sim.pr T A (p.ker.copies t)).app n

lemma π_face (t i n : ℕ) (x : (col p T (t+1)).X n) :
    π p T t n (((rows p T b hb).h t i).app n x) =
      (quot p T n).d t i (π p T (t+1) n x) := by
  exact T.lin_square (f := face (p.app n) t i) (g := LinearMap.snd _ _ _)
    (h := LinearMap.snd _ _ _) (k := d (p.ker.X n) t i) (fun _ => rfl) x

lemma π_diff (t n : ℕ) (x : (col p T (t+1)).X n) :
    π p T t n (((rows p T b hb).diff t).app n x) =
      (quot p T n).bd t (π p T (t+1) n x) := by
  let R := rows p T b hb
  change π p T t n (alt (fun i => (R.h t i).app n) (t+2) x) =
    alt ((quot p T n).d t) (t+2) (π p T (t+1) n x)
  rw [alt_apply, map_alt, alt_apply]
  exact alt_congr (fun i _ => π_face _ _ _ _ _ _ _ _)

lemma stable (t n : ℕ) (x : (col p T t).X (n+1)) (hx : π p T t (n+1) x = 0) :
    π p T t n ((col p T t).bd n x) = 0 := by
  unfold π at *
  erw [← (Sim.pr T A (p.ker.copies t)).bd n x, hx, map_zero]

  rfl

/-- A degreewise split surjection with contractible domain transfers
the horizontal bar estimate to the codomain. -/
theorem transfer (E : Sim.Extra A) (hs : ∀ n, Function.Surjective (p.app n))
    (hf : B.IsFree) (m : ℕ) (H : ∀ n, (quot p T n).Vanish m) :
    (T.apply B.mul).Vanish m := by
  have split (n : ℕ) : ∃ f : B.X n →ₗ[ℤ] A.X n, ∀ x, p.app n (f x) = x := by
    have := hf n
    exact split_surj _ (hs n)
  choose s h using split
  apply (rows p T s h).vanish_ker m (quot p T) (π p T)
  · exact fun t n => Sim.pr_surj T A (p.ker.copies t) n
  · exact π_diff p T s h
  · exact stable p T
  · exact H
  · exact fun t n => Sim.pr_kernel T A (p.ker.copies t) E n

end Nerve

/-- Reduction to the bar of a constant free abelian group. -/
theorem GFun.of_bar (T : GFun) (m : ℕ)
    (H : ∀ (M : Type) [AddCommGroup M] [Module.Free ℤ M],
      (T.apply (Bar.bar M).mul).Vanish m)
    (A : Sim) (hf : A.IsFree) (h0 : A.ExactAt 0) : (T.apply A.mul).Vanish m := by
  apply Nerve.transfer A.start T A.pathExtra (A.start_surj h0) hf
  intro n
  have := A.loops_free hf n
  exact H (A.loops.X n)

end
end XG.Chain
