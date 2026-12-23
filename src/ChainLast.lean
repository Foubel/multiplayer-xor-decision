import ChainExt

/-!
The final term Kᵃ is resolved by the fibres of the extension.
Each column is a degreewise tensor product of the integral group ring
of a tuple space with the a-th power for the kernel.
-/

namespace XG.Chain
noncomputable section

def GS.prod (Q P : GS) : GS where
  G n := Q.G n × P.G n
  d n i := (Q.d n i).prodMap (P.d n i)
  s n i := (Q.s n i).prodMap (P.s n i)
  dd n i j hi hj x := Prod.ext (Q.dd n i j hi hj x.1) (P.dd n i j hi hj x.2)
  id0 n i hi x := Prod.ext (Q.id0 n i hi x.1) (P.id0 n i hi x.2)
  id1 n i hi x := Prod.ext (Q.id1 n i hi x.1) (P.id1 n i hi x.2)
  lt n i j hi hj x := Prod.ext (Q.lt n i j hi hj x.1) (P.lt n i j hi hj x.2)
  gt n i j hj hi x := Prod.ext (Q.gt n i j hj hi x.1) (P.gt n i j hj hi x.2)

namespace Ext
open XG.Aug Fibre

variable {L : Sim} {Q P : GS} {c : ℕ} (E : Ext L Q P c)

def jj (n : ℕ) : Multiplicative (L.X n) →* Q.G n := E.j.app n

/-- Column of cells indexed by the initial point and `p` increments. -/
abbrev cells (L : Sim) (Q : GS) (a p : ℕ) : Sim :=
  (Q.prod (L.copies p).mul).algebra.tensor (L.mul.powers a)

def toTerm (a : ℕ) : Sim.Hom (cells L Q a 0) (E.term a) where
  app n := sum (E.jj n) a
  nat n i hi x := by
    apply Subtype.ext
    apply Eq.trans (E.term_face a n i hi _)
    exact sum_nat (L.d n i) (Q.d n i) (j := E.jj (n+1)) (j' := E.jj n)
      (E.d_square n i hi).left x

def cellFace (a p k : ℕ) : Sim.Hom (cells L Q a (p+1)) (cells L Q a p) where
  app n := side (E.jj n) a p k
  nat n i hi x := side_nat (L.d n i) (Q.d n i)
    (j := E.jj (n+1)) (j' := E.jj n) (E.d_square n i hi).left k x

def sections (n : ℕ) : Split (E.jj n) (E.π.app n) :=
  Fibre.split (E.seq n) (depth_inj (E.depth n))

def rows (hf : L.IsFree) (a : ℕ) :
    Sim.SplitRows (E.term a) (cells L Q a) where
  a := E.toTerm a
  h := E.cellFace a
  ins p n := (E.sections n).insert a p
  epi n := sum_surj (E.jj n) a
  join n := sum_join (E.jj n)
  dd p i j hi hj n := side_dd (E.jj n) i j hi hj
  head _ n := (E.sections n).head
  edge n := by
    have := hf n
    exact (E.sections n).edge
  next _ i _ n := (E.sections n).next i

/-- Connectivity of Kᵃ from that of the power of the kernel.
No splitting of the extension as a simplicial group is required. -/
theorem term_vanish (hf : L.IsFree) (a : ℕ) (h : (L.mul.powers a).Vanish a) :
    (E.term a).Vanish a := by
  apply (E.rows hf a).vanish
  intro p
  exact Sim.tensor_right _ (L.mul.powers_free a) h

end Ext
end
end XG.Chain
