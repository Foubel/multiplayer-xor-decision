import WireNegative
import WirePositive
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

/-! Primitive recursion proofs for finite tests on the wire representation. -/
namespace XG.Wire.PR
open Primrec
variable {A B : Type} [Primcodable A] [Primcodable B]

theorem allIn {p : A → B → Prop} {l : A → List B} (hl : Primrec l)
    (hp : PrimrecPred fun z : A × B => p z.1 z.2) : PrimrecPred fun a => ∀ b ∈ l a, p a b := by
  have he : PrimrecRel fun b a => p a b := hp.comp (snd.pair fst)
  exact he.forall_mem_list.comp hl Primrec.id

theorem anyIn {p : A → B → Prop} {l : A → List B} (hl : Primrec l)
    (hp : PrimrecPred fun z : A × B => p z.1 z.2) : PrimrecPred fun a => ∃ b ∈ l a, p a b := by
  have he : PrimrecRel fun b a => p a b := hp.comp (snd.pair fst)
  exact he.exists_mem_list.comp hl Primrec.id

theorem bounded {p : A → ℕ → Prop} {n : A → ℕ} (hn : Primrec n)
    (hp : PrimrecPred fun z : A × ℕ => p z.1 z.2) : PrimrecPred fun a => ∀ i < n a, p a i :=
  (allIn (p := p) (list_range.comp hn) hp).of_eq (by simp)

theorem askP {r : A → Raw} {i e : A → ℕ} (hr : Primrec r) (hi : Primrec i) (he : Primrec e) :
    Primrec fun a => ask (r a) (i a) (e a) :=
  (list_getD 0).comp ((list_getD []).comp (fst.comp (snd.comp (snd.comp (snd.comp hr)))) hi) he

theorem signP {r : A → Raw} {e : A → ℕ} (hr : Primrec r) (he : Primrec e) :
    Primrec fun a => sign (r a) (e a) :=
  (list_getD false).comp (snd.comp (snd.comp (snd.comp (snd.comp hr)))) he

theorem okP : PrimrecPred OK := by
  unfold OK
  refine .and (Primrec.eq.comp (list_length.comp ?_) fst) (.and ?_ (.and ?_ ?_))
  · exact fst.comp (snd.comp (snd.comp snd))
  · exact Primrec.eq.comp (list_length.comp (snd.comp (snd.comp (snd.comp snd)))) (fst.comp snd)
  · apply allIn
    · exact fst.comp (snd.comp (snd.comp snd))
    exact Primrec.eq.comp (list_length.comp snd) (fst.comp (snd.comp fst))
  · apply bounded fst
    apply bounded (fst.comp (snd.comp fst))
    exact nat_lt.comp (askP (fst.comp fst) (snd.comp fst) snd)
      (fst.comp (snd.comp (snd.comp (fst.comp fst))))

theorem xorP : Primrec₂ Bool.xor := dom_bool₂ _

theorem readP {r : A → Raw} {l : A → Word} {i : A → ℕ}
    (hr : Primrec r) (hl : Primrec l) (hi : Primrec i) :
    Primrec fun a => read (r a) (l a) (i a) := by
  unfold read
  apply list_map hl
  exact ((askP (hr.comp fst) (hi.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂

theorem parityP {r : A → Raw} {l : A → Word} (hr : Primrec r) (hl : Primrec l) :
    Primrec fun a => parity (r a) (l a) :=
  list_foldr (h := fun a (v : (ℕ × Bool) × Bool) => sign (r a) v.1.1 ^^ v.2) hl (const false)
    (xorP.comp (signP (hr.comp fst) (fst.comp (fst.comp snd))) (snd.comp snd)).to₂

end XG.Wire.PR
