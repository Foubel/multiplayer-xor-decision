import CycDilationDef

/-! Add a register indexed by an input slot and the outcomes. The
diagonal lift of an operator acts independently on every component. -/
namespace XG.Cyclic.Block
noncomputable section

abbrev Space (I : Type) (V : Type*) := PiLp 2 (fun _ : Option I => V)

variable {I : Type} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def coord (i : Option I) : Space I V →L[ℂ] V :=
  PiLp.proj 2 (fun _ => V) i

def fromRows (f : Option I → Space I V →L[ℂ] V) : Space I V →L[ℂ] Space I V :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ => V)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi f)

@[simp] theorem coord_apply (i : Option I) (x : Space I V) : coord i x = x i := rfl

@[simp] theorem fromRows_apply (f : Option I → Space I V →L[ℂ] V) (x : Space I V)
    (i : Option I) : fromRows f x i = f i x := rfl

theorem sum_coord {J : Type*} [Fintype J] (f : J → Space I V) (i : Option I) :
    (∑ j, f j) i = ∑ j, f j i := map_sum (coord i) f _

def diag (I : Type) [Fintype I] : (V →L[ℂ] V) →+* (Space I V →L[ℂ] Space I V) where
  toFun A := fromRows fun i => A.comp (coord i)
  map_zero' := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
    rfl
  map_one' := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
    rfl
  map_add' A B := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
    rfl
  map_mul' A B := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
    rfl

variable [Fintype I]

@[simp] theorem diag_apply (A : V →L[ℂ] V) (x : Space I V) (i : Option I) :
    diag I A x i = A (x i) := rfl

theorem diag_sym (A : V →L[ℂ] V) (h : Sym A) : Sym (diag I A) := by
  intro x y
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => h (x i) (y i)

theorem diag_good (A : V →L[ℂ] V) (h : Good A) : Good (diag I A) := by
  intro x
  rw [PiLp.inner_apply,Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => h (x i)

variable [DecidableEq I]

def embed (I : Type) [Fintype I] [DecidableEq I] : V →ₗᵢ[ℂ] Space I V where
  toFun x := PiLp.single 2 none x
  map_add' _ _ := PiLp.single_add 2 _
  map_smul' c x := by
    refine PiLp.ext fun i => ?_
    simp only [PiLp.single_apply,PiLp.smul_apply,RingHom.id_apply]
    split <;> simp
  norm_map' x := PiLp.norm_single 2 (fun _ => V) none x

@[simp] theorem embed_none (x : V) : embed I x none = x := PiLp.single_eq_same _ _ _

@[simp] theorem embed_some (x : V) (i : I) : embed I x (some i) = 0 :=
  PiLp.single_eq_of_ne 2 (show some i ≠ none by simp) _

theorem diag_embed (A : V →L[ℂ] V) (x : V) : diag I A (embed I x) = embed I (A x) := by
  refine PiLp.ext fun i => ?_
  cases i <;> simp

end
end XG.Cyclic.Block
