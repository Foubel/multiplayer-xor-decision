import AugGS
import AugShiftCoin

/-!
Le décalage des coinvariants est appliqué aux groupes simpliciaux.
Les sections équivariantes sont choisies séparément dans chaque degré,
sans relation avec les faces ou les dégénérescences.
-/

namespace XG.Aug
noncomputable section
open XG.Chain

structure Acts (A : GS) (Y : Sim) where
  r : ∀ n, Rep (A.G n) (Y.X n)
  face : ∀ n i, (r (n+1)).Respects (r n) (A.d n i) (Y.d n i)
  degen : ∀ n i, (r n).Respects (r (n+1)) (A.s n i) (Y.s n i)

namespace Acts

variable {A : GS} {Y Z : Sim} (ρ : Acts A Y)

def coin : Sim where
  X n := (ρ.r n).Coin
  d n i := (ρ.r (n+1)).cmap (ρ.r n) _ _ (ρ.face n i)
  s n i := (ρ.r n).cmap (ρ.r (n+1)) _ _ (ρ.degen n i)
  dd n i j hi hj z := by
    obtain ⟨x, rfl⟩ := (ρ.r (n+2)).toCoin_surj z
    exact congrArg (ρ.r n).toCoin (Y.dd n i j hi hj x)
  id0 n i hi z := by
    obtain ⟨x, rfl⟩ := (ρ.r n).toCoin_surj z
    exact congrArg (ρ.r n).toCoin (Y.id0 n i hi x)
  id1 n i hi z := by
    obtain ⟨x, rfl⟩ := (ρ.r n).toCoin_surj z
    exact congrArg (ρ.r n).toCoin (Y.id1 n i hi x)
  lt n i j hi hj z := by
    obtain ⟨x, rfl⟩ := (ρ.r (n+1)).toCoin_surj z
    exact congrArg (ρ.r (n+1)).toCoin (Y.lt n i j hi hj x)
  gt n i j hj hi z := by
    obtain ⟨x, rfl⟩ := (ρ.r (n+1)).toCoin_surj z
    exact congrArg (ρ.r (n+1)).toCoin (Y.gt n i j hj hi x)

def shift : Acts A ((A.powers 1).tensor Y) where
  r n := (ρ.r n).shift
  face n i := (ρ.r (n+1)).shift_respects _ _ _ (ρ.face n i)
  degen n i := (ρ.r n).shift_respects _ _ _ (ρ.degen n i)

def proj : Sim.Hom Y ρ.coin where
  app n := (ρ.r n).toCoin
  nat _ _ _ _ := rfl

def lower : Sim.Hom ρ.shift.coin Y where
  app n := (ρ.r n).lower
  nat n i _ x := ((ρ.r (n+1)).lower_natural _ _ _ (ρ.face n i) x).symm

theorem short (sp : ∀ n, (ρ.r n).Splitting) : Sim.Short ρ.lower ρ.proj where
  inj n := (ρ.r n).lower_inj (sp n)
  surj n := (ρ.r n).toCoin_surj
  ker n := (ρ.r n).lower_kernel

theorem tensor_free (hy : Y.IsFree) (hz : Z.IsFree) : (Y.tensor Z).IsFree := by
  intro n
  have := hy n
  have := hz n
  let b := Module.Free.chooseBasis ℤ (Y.X n)
  let d := Module.Free.chooseBasis ℤ (Z.X n)
  exact Module.Free.of_basis (b.tensorProduct d)

def shiftSplitting (free : ∀ n, IsFreeGroup (A.G n)) (n : ℕ) :
    (ρ.shift.r n).Splitting := by
  have := free n
  exact (Rep.freeSplitting (A.G n)).tensor (ρ.r n)

theorem coin_vanish (free : ∀ n, IsFreeGroup (A.G n)) (sp : ∀ n, (ρ.r n).Splitting)
    (hy : Y.IsFree) {m : ℕ} (hm : Y.Vanish m) : ρ.coin.Vanish m := by
  intro i hi
  induction i generalizing Y with
  | zero =>
    exact (ρ.short sp).right (hm _ hi) (fun j hj => False.elim (Nat.noConfusion hj))
  | succ i ih =>
    apply (ρ.short sp).right (hm _ hi)
    intro j hj
    cases hj
    exact ih ρ.shift (ρ.shiftSplitting free) (tensor_free (A.powers_free 1) hy)
      (Sim.tensor_right (A.powers 1) hy hm) (by omega)

end Acts
end
end XG.Aug
