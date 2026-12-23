import JetAction
import ConeKernel

/-! Transfert de profondeur au produit semi-direct du §5. L'effacement des
lettres extérieures aux axes de T rétracte l'inclusion dans le groupe ambiant,
même quand l'alphabet est vide. -/
namespace XG.Grid
noncomputable section
open SemidirectProduct

variable {k m n : ℕ} (q : Table k m n) {T M : Finset (Fin k)} {X : Type}

open scoped Classical in
def cutLetters (T : Finset (Fin k)) (X : Type) : G q X →* FreeGroup (Letters q T X) :=
  FreeGroup.lift (fun a => if h : a.Uses T then FreeGroup.of ⟨a,h⟩ else 1)

@[simp] theorem cut_emb (x : FreeGroup (Letters q T X)) :
    cutLetters q T X (emb q T X x) = x := by
  have e : (cutLetters q T X).comp (emb q T X) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    simp [emb,cutLetters,a.property]
  exact DFunLike.congr_fun e x

variable [Nonempty X]

def splitAxis (T M : Finset (Fin k)) (X : Type) [Nonempty X] :
    G q X →* Split.Semi (cBar q T M X) (cRef q T M X) :=
  (Split.encode _ _).comp (cutLetters q T X)

theorem split_basis (h : T ⊆ M) (g : FreeGroup (Index q T M X)) :
    splitAxis q T M X (basis q h X g).1 = inl g := by
  rw [basis_val,splitAxis,MonoidHom.comp_apply,cut_emb,
      Split.encode_embed _ _ (cRef_section q T M X)]

theorem split_right (h : T ⊆ M) {x : G q X} (hx : x ∈ axis q T X) (u : Fin k → X) :
    (splitAxis q T M X x).right = proj q M (eval q u x) := by
  obtain ⟨w,rfl⟩ := hx
  rw [splitAxis,MonoidHom.comp_apply,cut_emb,Split.encode_right,cBar_emb q h]

namespace Semi
variable {W C H : Type} [Group W] [Group H]

/-- Restriction de la composante droite, sans modification de l'action. -/
def restrict (N : Subgroup W) (f : H →* FreeGroup (W × C) ⋊[Split.shift W C] W)
    (h : ∀ x, (f x).right ∈ N) : H →* Jet.Extension N C where
  toFun x := ⟨(f x).left, ⟨(f x).right,h x⟩⟩
  map_one' := SemidirectProduct.ext (congrArg (fun z : FreeGroup (W × C) ⋊[Split.shift W C] W => z.left) (map_one f))
    (Subtype.ext (congrArg SemidirectProduct.right (map_one f)))
  map_mul' x y := SemidirectProduct.ext (congrArg (fun z : FreeGroup (W × C) ⋊[Split.shift W C] W => z.left) (map_mul f x y))
    (Subtype.ext (congrArg SemidirectProduct.right (map_mul f x y)))

theorem transfer (N : Subgroup W) (f : H →* FreeGroup (W × C) ⋊[Split.shift W C] W)
    (h : ∀ x, (f x).right ∈ N) {s : ℕ} {x : H} (hx : x ∈ delta H s)
    {g : FreeGroup (W × C)} (e : f x = inl g) :
    inl g ∈ delta (Jet.Extension N C) s := by
  have he : restrict N f h x = inl g := by
    exact SemidirectProduct.ext
      (congrArg (fun z : FreeGroup (W × C) ⋊[Split.shift W C] W => z.left) e)
      (Subtype.ext (congrArg SemidirectProduct.right e))
  rw [← he]
  exact delta_map _ hx

end Semi

theorem transfer_depth (h : T ⊆ M) {X : Type} [Nonempty X]
    (g : FreeGroup (Index q T M X)) (i : Fin k) (s : ℕ)
    (hG : (basis q h X g).1 ∈ delta (G q X) s)
    (hN : M ≠ Finset.univ → (basis q h X g).1 ∈ rel q T (insert i M) X s) :
    inl g ∈ delta (Jet.Extension (if M = Finset.univ then (⊤ : Subgroup (W q M))
      else N q M i) (Fixed q T M X)) s := by
  by_cases e : M = Finset.univ
  · rw [ite_eq_left e]
    exact Semi.transfer ⊤ (splitAxis q T M X) (fun _ => Subgroup.mem_top _) hG
      (split_basis q h g)
  · rw [ite_eq_right e]
    let B := A q T (insert i M) X
    let f := (splitAxis q T M X).comp B.subtype
    have right (x : B) : (f x).right ∈ N q M i := by
      let u : Fin k → X := fun _ => Classical.arbitrary X
      change (splitAxis q T M X x.1).right ∈ N q M i
      rw [split_right q h (A_axis x.2) u, N, MonoidHom.mem_ker, toW_proj]
      exact (mem_A.mp x.2).2 u
    obtain ⟨x,hx,hxg⟩ := hN e
    have eq : f x = inl g :=
      (congrArg (splitAxis q T M X) hxg).trans (split_basis q h g)
    exact Semi.transfer _ f right hx eq

#print axioms XG.Grid.transfer_depth
end
end XG.Grid
