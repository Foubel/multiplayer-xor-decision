import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

/-! A free basis adapted to a split projection of sets. The extra coordinate
is the *whole* free group on the quotient letters. The equivariance of this
basis is what is needed for the relative-depth estimate. -/
namespace XG.Split
noncomputable section
open SemidirectProduct
variable {A B C : Type} {W : Type} [Group W]

def shift (W C : Type) [Group W] : W →* MulAut (FreeGroup (W × C)) where
  toFun w := FreeGroup.freeGroupCongr ((Equiv.mulLeft w).prodCongr (Equiv.refl C))
  map_one' := by
    apply MulEquiv.ext
    intro x
    change FreeGroup.map _ x = x
    rw [show ⇑((Equiv.mulLeft (1:W)).prodCongr (Equiv.refl C)) = id by
      funext a; ext <;> simp]
    exact FreeGroup.map.id _
  map_mul' w v := by
    apply MulEquiv.ext
    intro x
    change FreeGroup.map _ x = FreeGroup.map _ (FreeGroup.map _ x)
    rw [FreeGroup.map.comp]
    congr 2
    funext a
    ext <;> simp [mul_assoc]

@[simp] theorem shift_of (w v : W) (x : C) :
    shift W C w (FreeGroup.of (v,x)) = FreeGroup.of (w*v,x) :=
  FreeGroup.map.of

variable (f : A → B) (c : B → A)

abbrev Letter := {a : A // a ≠ c (f a)}
abbrev Index := FreeGroup B × Letter f c
abbrev Semi := FreeGroup (Index f c) ⋊[shift (FreeGroup B) (Letter f c)] FreeGroup B

def base (a : A) : FreeGroup A := FreeGroup.of a * (FreeGroup.of (c (f a)))⁻¹

def embed : FreeGroup (Index f c) →* FreeGroup A :=
  FreeGroup.lift fun x => FreeGroup.map c x.1 * base f c x.2 * (FreeGroup.map c x.1)⁻¹

@[simp] theorem embed_of (w : FreeGroup B) (x : Letter f c) :
    embed f c (FreeGroup.of (w,x)) =
    FreeGroup.map c w * base f c x * (FreeGroup.map c w)⁻¹ := FreeGroup.lift_apply_of

theorem equivariance (w : FreeGroup B) :
    (embed f c).comp ((shift (FreeGroup B) (Letter f c)) w).toMonoidHom =
      (MulAut.conj (FreeGroup.map c w)).toMonoidHom.comp (embed f c) := by
  apply FreeGroup.ext_hom
  rintro ⟨v,x⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, shift_of, embed_of, map_mul,
      MulAut.conj_apply]
  group

def decode : Semi f c →* FreeGroup A :=
  SemidirectProduct.lift (embed f c) (FreeGroup.map c) (equivariance f c)

open scoped Classical in
def idx (x : A) : FreeGroup (Index f c) :=
  if h : x ≠ c (f x) then FreeGroup.of (1,⟨x,h⟩) else 1

def encode : FreeGroup A →* Semi f c :=
  FreeGroup.lift fun a => inl (idx f c a) * inr (FreeGroup.of (f a))

@[simp] theorem encode_of (a : A) :
    encode f c (FreeGroup.of a) = inl (idx f c a) * inr (FreeGroup.of (f a)) :=
  FreeGroup.lift_apply_of

@[simp] theorem embed_idx (x : A) : embed f c (idx f c x) = base f c x := by
  unfold idx
  split
  · simp
  · rename_i h
    rw [map_one, base, ← not_ne_iff.mp h, mul_inv_cancel]

@[simp] theorem decode_encode (x : FreeGroup A) : decode f c (encode f c x) = x := by
  have e : (decode f c).comp (encode f c) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    simp [decode,base]
  exact DFunLike.congr_fun e x

@[simp] theorem encode_right (x : FreeGroup A) :
    (encode f c x).right = FreeGroup.map f x := by
  have e : rightHom.comp (encode f c) = FreeGroup.map f := by
    apply FreeGroup.ext_hom
    intro a
    simp
  exact DFunLike.congr_fun e x

theorem encode_ref (hc : Function.RightInverse c f) (w : FreeGroup B) :
    encode f c (FreeGroup.map c w) = inr w := by
  have e : (encode f c).comp (FreeGroup.map c) = inr := by
    apply FreeGroup.ext_hom
    intro b
    simp [hc b,idx]
  exact DFunLike.congr_fun e w

theorem encode_base (hc : Function.RightInverse c f) (x : A) :
    encode f c (base f c x) = inl (idx f c x) := by
  rw [base,map_mul,map_inv,← FreeGroup.map.of (f := c),encode_ref _ _ hc,encode_of]
  group

theorem encode_embed (hc : Function.RightInverse c f) (x : FreeGroup (Index f c)) :
    encode f c (embed f c x) = inl x := by
  have e : (encode f c).comp (embed f c) = inl := by
    apply FreeGroup.ext_hom
    rintro ⟨w,a⟩
    rw [MonoidHom.comp_apply,embed_of,map_mul,map_mul,map_inv,encode_ref _ _ hc,
      encode_base _ _ hc,← map_inv]
    have hi : idx f c a = FreeGroup.of (1,a) := by simp [idx,a.property]
    rw [hi,← inl_aut,shift_of,mul_one]
  exact DFunLike.congr_fun e x

theorem encode_decode (hc : Function.RightInverse c f) (x : Semi f c) :
    encode f c (decode f c x) = x := by
  change encode f c (embed f c x.left * FreeGroup.map c x.right) = x
  rw [map_mul,encode_embed _ _ hc, encode_ref _ _ hc,inl_left_mul_inr_right]

def equiv (hc : Function.RightInverse c f) : FreeGroup A ≃* Semi f c :=
  { encode f c with left_inv := decode_encode f c, invFun := decode f c,
                    right_inv := encode_decode f c hc }

theorem embed_injective (hc : Function.RightInverse c f) : Function.Injective (embed f c) :=
  fun _ _ h => inl_injective (by rw [← encode_embed f c hc, ← encode_embed f c hc, h])

theorem embed_ker (hc : Function.RightInverse c f) (x : FreeGroup (Index f c)) :
    FreeGroup.map f (embed f c x) = 1 := by
  rw [← encode_right _ c,encode_embed _ _ hc,right_inl]

theorem embed_left {x : FreeGroup A} (h : FreeGroup.map f x = 1) :
    embed f c (encode f c x).left = x := by
  have e := decode_encode f c x
  change embed f c (encode f c x).left * FreeGroup.map c (encode f c x).right = x at e
  rwa [encode_right,h,map_one,mul_one] at e

def kernelEquiv (hc : Function.RightInverse c f) :
    FreeGroup (Index f c) ≃* (FreeGroup.map f).ker where
  toFun x := ⟨embed f c x, embed_ker _ _ hc x⟩
  invFun x := (encode f c x.val).left
  left_inv x := by simp [encode_embed _ _ hc]
  right_inv x := Subtype.ext (embed_left f c x.property)
  map_mul' x y := Subtype.ext (map_mul _ x y)

@[simp] theorem kernelEquiv_val (hc : Function.RightInverse c f)
    (x : FreeGroup (Index f c)) : ↑(kernelEquiv f c hc x) = embed f c x := rfl

end
end XG.Split
