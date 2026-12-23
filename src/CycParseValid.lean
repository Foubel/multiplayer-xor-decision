import CycParseShape

/-! Reconstruction, including the modulus and every target bit. -/
namespace XG.Cyclic.Parse
open Bits.Wire
variable {k : ℕ}

private theorem field_bits (l : List Bool) {pos h : ℕ} (j : Fin h)
    (hend : pos + h ≤ l.length) :
    (put h (read l pos h))[j.val]? = l[pos+j.val]? := by
  have he : pos+j.val < l.length := (Nat.add_lt_add_left j.isLt pos).trans_le hend
  rw [RatPoly.Parse.put_read,takeBits,List.getElem?_ofFn,dite_eq_left j.isLt]
  simp only [List.getElem?_eq_getElem he,Option.getD_some]

theorem build_modulus (l : List Bool) (h : valid k l) (j : Fin (count l)) :
    (build k l h).wire[count l + 1 + j.val]? = l[count l + 1 + j.val]? := by
  change (build k l h).wire[(build k l h).h + 1 + j.val]? = _
  rw [(build k l h).modulus_at j.val j.isLt]
  exact field_bits l j h.1.start_le

theorem build_target (l : List Bool) (h : valid k l) (e : Fin (clauses k l))
    (j : Fin (count l)) :
    (build k l h).wire[targetPos k (count l) e.val + j.val]? =
      l[targetPos k (count l) e.val + j.val]? := by
  change (build k l h).wire[targetPos k (build k l h).h e.val + j.val]? = _
  rw [(build k l h).target_at e j.val j.isLt]
  change (put (count l) ((targetValue k l e.val : ZMod (modulus l))).val)[j.val]? = _
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (h.2.2 _ e.isLt)]
  exact field_bits l j (h.1.target_end e.isLt)

theorem build_question (l : List Bool) (h : valid k l) (e : Fin (clauses k l))
    (i : Fin k) (j : Fin (count l)) :
    (build k l h).wire[questionPos k (count l) e.val i.val + j.val]? =
      l[questionPos k (count l) e.val i.val + j.val]? := by
  change (build k l h).wire[questionPos k (build k l h).h e.val i.val + j.val]? = _
  rw [(build k l h).question_at e i j.val j.isLt]
  exact field_bits l j (h.1.question_end e.isLt i)

private theorem position {h m p : ℕ} (hh : 0 < h) (hl : start h ≤ p)
    (hu : p < start h + m * stride k h) :
    ∃ (e : Fin m) (j : Fin h), p = targetPos k h e.val + j.val ∨
      ∃ i : Fin k, p = questionPos k h e.val i.val + j.val := by
  let d := stride k h
  let a := p-start h
  have ha : a < m*d := by unfold a d; omega
  let e : Fin m := ⟨a/d,(Nat.div_lt_iff_lt_mul (stride_pos k hh)).mpr ha⟩
  let r := a % d
  have hp : p = targetPos k h e.val + r := by
    have := Nat.div_add_mod a d
    rw [Nat.mul_comm d] at this
    change p = start h + a/d*d + a%d
    have : p = start h + a := by unfold a; omega
    omega
  by_cases hz : r < h
  · exact ⟨e,⟨r,hz⟩,.inl hp⟩
  have hr : r < (k+1)*h := Nat.mod_lt a (stride_pos k hh)
  rw [Nat.succ_mul] at hr
  let t := r-h
  have ht : t < k*h := by unfold t; omega
  refine ⟨e,⟨t%h,Nat.mod_lt t hh⟩,.inr ⟨⟨t/h,(Nat.div_lt_iff_lt_mul hh).mpr ht⟩,?_⟩⟩
  have hd := Nat.div_add_mod t h
  rw [Nat.mul_comm h] at hd
  change p = targetPos k h e.val + h + t/h*h + t%h
  have : t+h = r := by unfold t; omega
  omega

theorem wire_build (k : ℕ) (l : List Bool) (h : valid k l) :
    (build k l h).wire = l := by
  have he := build_length l h
  have hs : count l + 1 + count l ≤ l.length := h.1.start_le
  obtain ⟨v,hv⟩ := RatPoly.Parse.has_header l (by omega)
  apply List.ext_getElem?
  intro p
  by_cases hp : p < l.length
  · by_cases hh : p < count l + 1
    · have h' : p < (header (count l)).length := by simpa [header] using hh
      rw [Game.wire]
      change (header (count l) ++ _)[p]? = _
      rw [List.getElem?_append_left h']
      exact (List.getElem?_append_left (l₂ := v) h').symm.trans (congrArg (·[p]?) hv.symm)
    by_cases hr : p < start (count l)
    · unfold start at hr
      let j : Fin (count l) := ⟨p-(count l+1),by omega⟩
      rw [show p = count l+1+j.val by unfold j; simp; omega]
      exact build_modulus l h j
    obtain ⟨e,j,hpos | ⟨i,hpos⟩⟩ :=
      position h.1.1 (Nat.le_of_not_gt hr) (hp.trans_eq h.1.total)
    · rw [hpos]
      exact build_target l h e j
    · rw [hpos]
      exact build_question l h e i j
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem valid_iff (k : ℕ) (l : List Bool) : valid k l ↔ ∃ s : Game k, s.wire = l := by
  constructor
  · exact fun h => ⟨build k l h,wire_build k l h⟩
  · rintro ⟨s,rfl⟩
    exact s.valid_wire

#print axioms valid_iff
end XG.Cyclic.Parse

