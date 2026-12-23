import ChainCenter
import ChainRank

/-!
Bar construction in all finite ranks. Projection onto the last n
coordinates and inclusion of the first give a central extension with
weight one, so the same finite filtration used for dimension quotients
also treats the direct-sum step.
-/

namespace XG.Chain.Rank
noncomputable section
open XG.Aug Bar

abbrev Vec (n : ℕ) := Word ℤ n

def embed (n : ℕ) : ℤ →ₗ[ℤ] Vec (n+1) :=
  (pushMap ℤ n).comp (LinearMap.inl ℤ ℤ (Vec n))

def drop (n : ℕ) : Vec (n+1) →ₗ[ℤ] Vec n := d ℤ n 0

lemma drop_push (n : ℕ) (u : ℤ) (x : Vec n) : drop n (push u x) = x :=
  cut_push_zero u x

lemma drop_embed (n : ℕ) (u : ℤ) : drop n (embed n u) = 0 :=
  drop_push n u 0

lemma embed_drop (n : ℕ) (x : Vec (n+1)) (h : drop n x = 0) : embed n (x 0) = x := by
  have he := push_decompose n x
  rw [ins_zero, show cut n 0 x = 0 from h] at he
  have h0 : push 0 (0 : Vec n) = 0 := map_zero (pushMap ℤ n)
  rw [h0, add_zero] at he
  exact he

lemma embed_inj (n t : ℕ) :
    Function.Injective (mulMap (act (embed n) t)) := by
  intro x y he
  apply Multiplicative.toAdd.injective
  funext k
  exact congrArg (fun u : Multiplicative (Word (Vec (n+1)) t) => u.toAdd k 0) he

lemma act_exact (n t : ℕ) :
    Exact (mulMap (act (embed n) t)) (mulMap (act (drop n) t)) where
  surj x := by
    refine ⟨Multiplicative.ofAdd (fun k : Fin t => push 0 (x.toAdd k)), ?_⟩
    apply Multiplicative.toAdd.injective
    funext k
    exact drop_push n 0 _
  ker x := by
    constructor
    · intro hx
      refine ⟨Multiplicative.ofAdd (fun k : Fin t => x.toAdd k 0), ?_⟩
      apply Multiplicative.toAdd.injective
      funext k
      exact embed_drop n (x.toAdd k)
        (congrArg (fun y : Multiplicative (Word (Vec n) t) => y.toAdd k) hx)
    · rintro ⟨y, rfl⟩
      apply Multiplicative.toAdd.injective
      funext k
      exact drop_embed n (y.toAdd k)

def extension (n : ℕ) : Ext (bar ℤ) (bar (Vec (n+1))).mul (bar (Vec n)).mul 1 where
  j := (Bar.map (embed n)).mul
  π := (Bar.map (drop n)).mul
  seq t := act_exact n t
  depth t := depth_one _ (embed_inj n t)

lemma freeTr_bar (M : Type) [AddCommGroup M] [Module.Free ℤ M] :
    Ext.FreeTr (bar M).mul := by
  intro n r _
  have : Module.Free ℤ (Additive ((bar M).mul.G n)) := bar_free (M := M) n
  exact freeTr_comm _ r

lemma finite_rank (n : ℕ) : (bar (Vec n)).mul.Bound 1 := by
  induction n with
  | zero =>
    intro m i hi x _
    have hx : x = 0 := Subtype.ext (trivial_power
      (G := Multiplicative (Word (Vec 0) i)) (show 0 < m by omega) x.property)
    exact ⟨0, by rw [map_zero, hx]⟩
  | succ n ih =>
    have : Module.Free ℤ (Vec n) := bar_free (M := ℤ) n
    exact (extension n).bound (bar_free (M := ℤ)) (freeTr_bar _) (by omega) rank_one ih

end
end XG.Chain.Rank
