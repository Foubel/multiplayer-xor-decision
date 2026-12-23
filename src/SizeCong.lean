import SizeCongCover
import CostPos
import CostBounds

/-!
Le quotient de détection est codé par une coordonnée modulo b par mot
positif non vide de longueur au plus s. On obtient aussi une borne simple
en remplaçant le nombre de mots par (n+1)^s.
-/
namespace XG.Size
open Aug FinDet RatPoly

theorem card_cong_words (n s b : ℕ) (hb : 0 < b) :
    Nat.card (FreeGroup (Fin n) ⧸ cong (FreeGroup (Fin n)) (s+1) b) ≤
      b^((words n s).length - 1) := by
  let w (j : Fin (words n s).length) := rpos ((words n s).get j)
  have hw (x : FreeGroup (Fin n)) :
      atom x ∈ Submodule.span ℤ (Set.range fun j => atom (w j)) ⊔ fil (FreeGroup (Fin n)) (s+1) :=
    word_cover n s (atom x)
  simpa only [Fintype.card_fin] using
    card_cong_cover w hw ⟨0,length_words_pos _ _⟩ hb

theorem card_cong (n s b : ℕ) (hb : 0 < b) :
    Nat.card (FreeGroup (Fin n) ⧸ FinDet.cong (FreeGroup (Fin n)) (s+1) b) ≤ b^((n+1)^s) :=
  (card_cong_words n s b hb).trans
    (Nat.pow_le_pow_right hb ((Nat.sub_le _ _).trans (length_words _ _)))

#print axioms card_cong_words
#print axioms card_cong
end XG.Size
