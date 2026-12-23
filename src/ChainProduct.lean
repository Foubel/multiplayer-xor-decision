import ChainWord

/-!
Products and powers of simplicial abelian groups. A contraction of
the first factor can be used after any functor to abelian groups,
provided we restrict it to the kernel of projection.
-/

namespace XG.Chain.Sim
noncomputable section

def prod (A B : Sim) : Sim where
  X n := A.X n × B.X n
  d n i := (A.d n i).prodMap (B.d n i)
  s n i := (A.s n i).prodMap (B.s n i)
  dd n i j hi hj x := Prod.ext (A.dd n i j hi hj x.1) (B.dd n i j hi hj x.2)
  id0 n i hi x := Prod.ext (A.id0 n i hi x.1) (B.id0 n i hi x.2)
  id1 n i hi x := Prod.ext (A.id1 n i hi x.1) (B.id1 n i hi x.2)
  lt n i j hi hj x := Prod.ext (A.lt n i j hi hj x.1) (B.lt n i j hi hj x.2)
  gt n i j hj hi x := Prod.ext (A.gt n i j hj hi x.1) (B.gt n i j hj hi x.2)

/-- A fixed number of copies in each degree. -/
def copies (A : Sim) (p : ℕ) : Sim where
  X n := Bar.Word (A.X n) p
  d n i := Bar.act (A.d n i) p
  s n i := Bar.act (A.s n i) p
  dd n i j hi hj x := funext (fun k => A.dd n i j hi hj (x k))
  id0 n i hi x := funext (fun k => A.id0 n i hi (x k))
  id1 n i hi x := funext (fun k => A.id1 n i hi (x k))
  lt n i j hi hj x := funext (fun k => A.lt n i j hi hj (x k))
  gt n i j hj hi x := funext (fun k => A.gt n i j hj hi (x k))

def snd (A B : Sim) : Map (A.prod B) B where
  app n := LinearMap.snd ℤ (A.X n) (B.X n)
  nat _ _ _ _ := rfl
  deg _ _ _ _ := rfl

def put (A B : Sim) : Map B (A.prod B) where
  app n := LinearMap.inr ℤ (A.X n) (B.X n)
  nat n i _ _ := Prod.ext (map_zero (A.d n i)) rfl
  deg n i _ _ := Prod.ext (map_zero (A.s n i)) rfl

variable {A B C : Sim}

def Hty.prod (H : Hty A B) (C : Sim) : Hty (A.prod C) (B.prod C) where
  h n i := (H.h n i).prodMap (C.s n i)
  mid n i hi x :=
    Prod.ext (H.mid n i hi x.1)
      ((C.id1 n i (by omega) x.2).trans (C.id0 n (i+1) hi x.2).symm)
  lt n i j hi hj x := Prod.ext (H.lt n i j hi hj x.1) (C.lt n i j hi hj x.2)
  gt n i j hj hi x := Prod.ext (H.gt n i j hj hi x.1) (C.gt n i j hj hi x.2)

variable (T : GFun) (A B : Sim)

def pr : Hom (T.apply (A.prod B).mul) (T.apply B.mul) :=
  T.onHom (A.snd B).toHom.mul

lemma pr_surj (n : ℕ) : Function.Surjective ((pr T A B).app n) := by
  intro x
  exact ⟨T.map ((A.put B).mul.app n) x,
    T.retract (f := (A.put B).mul.app n) (g := (A.snd B).mul.app n) (fun _ => rfl) x⟩

lemma pr_kernel (E : Extra A) (n : ℕ) :
    (T.apply (A.prod B).mul).ExactIn (fun j => LinearMap.ker ((pr T A B).app j)) n := by
  let H := E.homotopy.prod B
  apply (T.onHty H).kernel (pr T A B)
  · intro j x hx
    have hl : ∀ x, (A.prod B).mul.d j 0 (mulMap (H.h j 0) x) =
        (A.put B).mul.app j ((A.snd B).mul.app j x) := by
      intro y
      apply Multiplicative.toAdd.injective
      exact Prod.ext (E.lo j y.toAdd.1) (B.id0 j 0 (by omega) y.toAdd.2)
    exact (T.square hl x).trans ((congrArg (T.map ((A.put B).mul.app j)) hx).trans (map_zero _))
  · intro j x
    have hh : ∀ x, (A.prod B).mul.d j (j+1) (mulMap (H.h j j) x) = x := by
      intro y
      apply Multiplicative.toAdd.injective
      exact Prod.ext (E.hi j y.toAdd.1) (B.id1 j j (by omega) y.toAdd.2)
    exact T.retract hh x
  · intro j i _ x hx
    have he : ∀ x, (A.snd B).mul.app (j+1) (mulMap (H.h j i) x) =
        B.mul.s j i ((A.snd B).mul.app j x) := fun _ => rfl
    exact (T.square he x).trans
      ((congrArg (T.map (B.mul.s j i)) hx).trans (map_zero _))

end
end XG.Chain.Sim
