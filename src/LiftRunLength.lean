import LiftRunCoefficient

/-! An alternating coefficient detecting every nonempty reduced word.
Compress a maximal run of copies of one generator to one index. Its
multiplicity is a nonzero factor of the coefficient because a reduced
run has constant sign. -/
namespace XG.LiftRun
open Wire (Word)
namespace Fox
open Aug

def Supports (w : Word) (I : List ℕ) : Prop :=
  ∀ J, Alternating J → atWord J w ≠ 0 → List.Sublist J I

theorem supports_nil : Supports [] [] := by
  rintro (_|⟨j,J⟩) _ hn
  · exact .refl _
  · exact (hn (atWord_one j J)).elim

theorem Supports.cons (u : Letter) {w : Word} {I : List ℕ} (h : Supports w I) :
    Supports (u::w) (u.1::I) := by
  rintro (_|⟨j,J⟩) ha hn
  · exact List.nil_sublist _
  · by_cases e : atWord (j::J) w = 0
    · rw [advance u w ha,e,zero_add] at hn
      split at hn
      · rename_i he
        subst j
        exact (h J ha.tail (right_ne_zero_of_mul hn)).cons_cons _
      · contradiction
    · exact (h _ ha e).cons _

theorem Supports.contract {w : Word} {I : List ℕ} {i : ℕ} (h : Supports w (i::i::I)) :
    Supports w (i::I) := by
  rintro (_|⟨j,J⟩) ha hn
  · exact List.nil_sublist _
  · rcases List.cons_sublist_cons'.mp (h _ ha hn) with hs | ⟨rfl,hs⟩
    · exact hs
    · apply List.cons_sublist_cons.mpr
      cases J with
      | nil => exact List.nil_sublist _
      | cons k J =>
        rcases List.cons_sublist_cons'.mp hs with hs | ⟨e,_⟩
        · exact hs
        · exact ((List.isChain_cons_cons.mp ha).1 e.symm).elim

structure Peak (u : Letter) (w : Word) (I : List ℕ) : Prop where
  len : I.length ≤ w.length
  alt : Alternating (u.1::I)
  sub : Supports (u::w) (u.1::I)
  nz : atWord (u.1::I) (u::w) ≠ 0
  many : ∃ c : ℕ, atWord (u.1::I) (u::w) = ((c:ℤ)+1) * (sign u * atWord I (u::w))

theorem new_peak (u : Letter) {w : Word} {I : List ℕ}
    (hl : I.length ≤ w.length) (ha : Alternating (u.1::I))
    (hs : Supports w I) (hn : atWord I w ≠ 0) : Peak u w I := by
  have hz : atWord (u.1::I) w = 0 := by
    by_contra he
    exact Nat.not_succ_le_self _ (hs _ ha he).length_le
  have e : atWord (u.1::I) (u::w) = sign u * atWord I w := by
    rw [advance u w ha,hz,ite_eq_left rfl,zero_add]
  refine ⟨hl,ha,hs.cons u,e.symm ▸ mul_ne_zero (sign_ne u) hn,0,?_⟩
  rw [e,unchanged u w ha]
  simp

theorem Peak.repeat {u : Letter} {w : Word} {I : List ℕ}
    (h : Peak u w I) : Peak u (u::w) I := by
  obtain ⟨c,hc⟩ := h.many
  have hn : sign u * atWord I (u::w) ≠ 0 :=
    right_ne_zero_of_mul (hc ▸ h.nz)
  have he : atWord (u.1::I) (u::u::w) =
      (((c+1:ℕ):ℤ)+1) * (sign u * atWord I (u::w)) := by
    rw [advance u _ h.alt,ite_eq_left rfl,hc,Nat.cast_succ,add_mul ((c:ℤ)+1) 1,one_mul]
  refine ⟨h.len.trans (Nat.le_succ _),h.alt,(h.sub.cons u).contract,?_,c+1,?_⟩
  · rw [he]
    exact mul_ne_zero (by omega) hn
  · rw [he,unchanged u (u::w) h.alt]

theorem peak {u : Letter} {w : Word} (h : FreeGroup.IsReduced (u::w)) :
    ∃ I, Peak u w I := by
  induction w generalizing u with
  | nil =>
    refine ⟨[],new_peak u le_rfl (List.isChain_singleton _) supports_nil ?_⟩
    rw [atWord_empty]
    decide
  | cons v w ih =>
    obtain ⟨he,hr⟩ := FreeGroup.isReduced_cons_cons.mp h
    obtain ⟨I,hI⟩ := ih hr
    by_cases e : u.1 = v.1
    · have h' : u = v := Prod.ext e (he e)
      subst u
      exact ⟨I,hI.repeat⟩
    · exact ⟨v.1::I,new_peak u (Nat.succ_le_succ hI.len)
        (List.isChain_cons_cons.mpr ⟨e,hI.alt⟩) hI.sub hI.nz⟩

end Fox

theorem reduced_short {w : Word} {d : ℕ} (hr : FreeGroup.IsReduced w)
    (hl : w.length < d) (hd : FreeGroup.mk w ∈ delta (FreeGroup ℕ) d) : w = [] := by
  cases w with
  | nil => rfl
  | cons u v =>
    obtain ⟨I,hI⟩ := Fox.peak hr
    have le : (u.1::I).length+1 ≤ d := Nat.lt_of_le_of_lt (Nat.succ_le_succ hI.len) hl
    exact (hI.nz (Fox.atWord_zero (delta_anti le hd))).elim

#print axioms reduced_short
end XG.LiftRun
