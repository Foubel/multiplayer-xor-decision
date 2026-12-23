import EraseSpec

/-! The origin is a new letter in each free group. Wrapping a signed
word implements the section sending a letter to its successor times the
inverse origin. Erasing the origin also works on arbitrary witnesses. -/
namespace XG.Marked
open XG.LiftRun
variable {k m n : ℕ}

def tagEquiv (s : ℕ) : Option (Fin s) ≃ Fin (s+1) where
  toFun := tag
  invFun := Fin.cases none some
  left_inv := by intro x; cases x <;> simp [tag]
  right_inv := by intro j; cases j using Fin.cases <;> simp [tag]

theorem mk_wrap (w : Letters m) :
    FreeGroup.mk (wrap w) = Pointed.encode (tagEquiv m) (FreeGroup.mk w) := by
  induction w with
  | nil => exact (map_one _).symm
  | cons p w ih =>
    rcases p with ⟨i,b⟩
    cases b
    · change FreeGroup.of 0 * (FreeGroup.of i.succ)⁻¹ * FreeGroup.mk (wrap w) =
        Pointed.encode (tagEquiv m) ((FreeGroup.of i)⁻¹ * FreeGroup.mk w)
      rw [ih,map_mul,map_inv,Pointed.encode_of,mul_inv_rev,inv_inv]
      rfl
    · change FreeGroup.of i.succ * (FreeGroup.of 0)⁻¹ * FreeGroup.mk (wrap w) =
        Pointed.encode (tagEquiv m) (FreeGroup.of i * FreeGroup.mk w)
      rw [ih,map_mul,Pointed.encode_of]
      rfl

variable (q : Table k m n)

private theorem grow_none (i : Fin k) :
    grow q i (tagEquiv m none) = tagEquiv n none := rfl

private theorem grow_some (i : Fin k) (e : Fin m) :
    grow q i (tagEquiv m (some e)) = tagEquiv n (q i e) := by
  simp [grow,base,tagEquiv,tag]

theorem grow_encode (i : Fin k) (x : FreeGroup (Fin m)) :
    FreeGroup.map (grow q i) (Pointed.encode (tagEquiv m) x) =
      Pointed.encode (tagEquiv n) (Pointed.read q i x) := by
  have h : (FreeGroup.map (grow q i)).comp (Pointed.encode (tagEquiv m)) =
      (Pointed.encode (tagEquiv n)).comp (Pointed.read q i) := by
    apply FreeGroup.ext_hom
    intro e
    cases he : q i e <;> simp [grow_none,grow_some,he,Pointed.letter]
  exact DFunLike.congr_fun h x

theorem grow_erase (i : Fin k) (x : FreeGroup (Fin (m+1))) :
    Pointed.read q i (Pointed.erase (tagEquiv m) x) =
      Pointed.erase (tagEquiv n) (FreeGroup.map (grow q i) x) := by
  have h : (Pointed.read q i).comp (Pointed.erase (tagEquiv m)) =
      (Pointed.erase (tagEquiv n)).comp (FreeGroup.map (grow q i)) := by
    apply FreeGroup.ext_hom
    intro j
    obtain ⟨e,rfl⟩ := (tagEquiv m).surjective j
    cases e <;> simp [grow_none,grow_some,Pointed.letter]
  exact DFunLike.congr_fun h x

variable (t : ℕ) (w : Letters m)

private theorem erase_solution (z : Letters (m+1))
    (h : XG.LiftRun.Solves (grow q) t (wrap w) z) :
    deep t (Pointed.erase (tagEquiv m) (FreeGroup.mk z)) ∧
      ∀ i, Pointed.read q i (Pointed.erase (tagEquiv m) (FreeGroup.mk z)) =
        Pointed.read q i (FreeGroup.mk w) := by
  refine ⟨Pointed.deep_map _ h.1,fun i => ?_⟩
  rw [grow_erase,h.2 i,mk_wrap,grow_encode,Pointed.erase_encode]

theorem solves_iff (v : Letters m) :
    Solves q t w v ↔ XG.LiftRun.Solves (grow q) t (wrap w) (wrap v) := by
  constructor
  · intro h
    rw [XG.LiftRun.Solves,mk_wrap,mk_wrap]
    refine ⟨Pointed.deep_map _ h.1,fun i => ?_⟩
    rw [grow_encode,grow_encode,h.2 i]
  · intro h
    simpa only [Solves,mk_wrap,Pointed.erase_encode] using erase_solution q t w (wrap v) h

theorem exists_iff :
    (∃ v, Solves q t w v) ↔ ∃ z, XG.LiftRun.Solves (grow q) t (wrap w) z := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨wrap v,(solves_iff q t w v).mp hv⟩
  · rintro ⟨z,hz⟩
    refine ⟨(Pointed.erase (tagEquiv m) (FreeGroup.mk z)).toWord,?_⟩
    rw [Solves,FreeGroup.mk_toWord]
    exact erase_solution q t w z hz

#print axioms solves_iff
#print axioms exists_iff
end XG.Marked
