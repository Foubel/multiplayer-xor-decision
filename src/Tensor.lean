import Telescope
import Witness

/-! A combinatorial witness provides a tensor product of local permutation
involutions, hence a perfect finite dimensional binary projective strategy. -/
namespace XG.Tensor
noncomputable section
variable {k m n d : ℕ} (s : Switch k n d) (hs : Invol s)

def applyAt (i : Fin k) (x : Fin n) (a : BasisIdx k d) : BasisIdx k d :=
  Function.update a i (s i x (a i))

include hs in
theorem apply_twice (i : Fin k) (x : Fin n) : Function.Involutive (applyAt s i x) := by
  intro a
  simp [applyAt, hs i x _]

theorem apply_swap {i j : Fin k} (h : i ≠ j) (x y : Fin n) (a : BasisIdx k d) :
    applyAt s i x (applyAt s j y a) = applyAt s j y (applyAt s i x a) := by
  funext b
  by_cases bi : b = i
  · subst b; simp [applyAt,h,h.symm]
  by_cases bj : b = j
  · subst b; simp [applyAt,h,h.symm]
  simp [applyAt,bi,bj]

def perm (hs : Invol s) (i : Fin k) (x : Fin n) : Equiv.Perm (BasisIdx k d) :=
  ⟨applyAt s i x, applyAt s i x, apply_twice s hs i x, apply_twice s hs i x⟩

def U (hs : Invol s) (i : Fin k) (x : Fin n) : Space k d ≃ₗᵢ[ℂ] Space k d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (perm s hs i x)

theorem U_apply (i : Fin k) (x : Fin n) (v : Space k d) (a : BasisIdx k d) :
    U s hs i x v a = v (applyAt s i x a) := rfl

theorem U_square (i : Fin k) (x : Fin n) : U s hs i x * U s hs i x = 1 := by
  apply LinearIsometryEquiv.ext
  intro v
  ext a
  change v (applyAt s i x (applyAt s i x a)) = v a
  rw [apply_twice s hs i x a]

theorem U_cross (i j : Fin k) (h : i ≠ j) (x y : Fin n) :
    Commute (U s hs i x) (U s hs j y) := by
  apply LinearIsometryEquiv.ext
  intro v
  ext a
  change v (applyAt s j y (applyAt s i x a)) = v (applyAt s i x (applyAt s j y a))
  rw [apply_swap s h]

def fromUnit (hs : Invol s) (v : Space k d) (hv : ‖v‖ = 1) : Play k n (Space k d) :=
  ⟨v,hv,U s hs,U_square s hs,U_cross s hs⟩

theorem is_local (v : Space k d) (hv : ‖v‖ = 1) : Local (fromUnit s hs v hv) := by
  intro i x
  refine ⟨fun a b => if s i x a = b then 1 else 0, ?_⟩
  intro u a
  change u (applyAt s i x a) = _
  simp [ite_mul,applyAt]

variable (q : Table k m n) (t : Targets m)

theorem product_apply (e : Fin m) (l : List (Fin k)) (hl : l.Nodup)
    (v : Space k d) (a : BasisIdx k d) :
    ((l.map fun i => U s hs i (q i e)).prod) v a =
    v (fun j => if j ∈ l then s j (q j e) (a j) else a j) := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons,List.prod_cons,LinearIsometryEquiv.coe_mul,Function.comp_apply,
      U_apply,ih hl.2]
    apply congrArg (fun x : BasisIdx k d => v x)
    funext j
    by_cases h : j = i
    · subst j; simp [applyAt,hl.1]
    simp [applyAt,h]

def amp : Option (ZMod 2) → ℂ
  | none => 0
  | some a => phase a

theorem amp_shift (u : Option (ZMod 2)) (t : ZMod 2) :
    amp (u.map (fun b => t + b)) = phase t * amp u := by
  cases u <;> simp [amp,phase_add]

def vec (c : Mark k d) : Space k d := WithLp.toLp 2 (fun a => amp (c a))

theorem vec_ne (c : Mark k d) (hc : ∃ a, c a ≠ none) : vec c ≠ 0 := by
  obtain ⟨a,ha⟩ := hc
  intro h
  have he : amp (c a) = 0 := congrArg (fun v : Space k d => v a) h
  cases h' : c a with
  | none => exact ha h'
  | some b =>
    rw [h', amp] at he
    have := norm_phase b
    rw [he, norm_zero] at this
    exact zero_ne_one this

theorem of_witness (h : Witness q t d) : TensorPerfect q t := by
  obtain ⟨hd,s,hs,c,hc⟩ := h
  let v := vec c
  have hv : v ≠ 0 := vec_ne c hc.1
  let z : ℂ := (↑‖v‖)⁻¹
  have hunit : ‖z • v‖ = 1 := by
    unfold z; rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨d,hd,fromUnit s hs _ hunit,is_local s hs _ hunit, ?_⟩
  intro e
  change ((List.finRange k).map fun i => U s hs i (q i e)).prod (z • v) =
    phase (t e) • z • v
  rw [map_smul,smul_comm (phase (t e))]
  apply congrArg (fun w : Space k d => z • w)
  ext a
  rw [product_apply _ _ _ _ _ (List.nodup_finRange k)]
  simp only [List.mem_finRange,ite_true]
  change amp (c (fun i => s i (q i e) (a i))) = phase (t e) * amp (c a)
  rw [hc.2,amp_shift]

end
end XG.Tensor
