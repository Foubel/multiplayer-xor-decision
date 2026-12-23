import CostParseShape

/- Every accepted tape comes from a game. The length test alone is sufficient
   because every target bit and every label of the right width are legal. -/
namespace XG.RatPoly.Parse
open Bits.Wire
variable {k : ℕ}

private theorem bit_cast (b : Bool) : decide ((b.toNat : ZMod 2).val = 1) = b := by
  cases b <;> decide

theorem build_target (l : List Bool) (h : valid k l) (e : Fin (clauses k l)) :
    (build k l h).wire[targetPos k (count l) e.val]? =
      l[targetPos k (count l) e.val]? := by
  have he : targetPos k (count l) e.val < l.length :=
    ((build k l h).target_lt e).trans_eq (build_length l h)
  change (build k l h).wire[targetPos k (build k l h).h e.val]? = _
  rw [(build k l h).target_at e]
  change some (decide ((((l[targetPos k (count l) e.val]?).getD false).toNat :
    ZMod 2).val = 1)) = _
  rw [bit_cast, List.getElem?_eq_getElem he]
  rfl

theorem build_question (l : List Bool) (h : valid k l) (e : Fin (clauses k l))
    (i : Fin k) (j : Fin (count l)) :
    (build k l h).wire[questionPos k (count l) e.val i.val + j.val]? =
      l[questionPos k (count l) e.val i.val + j.val]? := by
  let p := questionPos k (count l) e.val i.val
  have hend : p + count l ≤ l.length :=
    ((build k l h).question_end e i).trans_eq (build_length l h)
  have he : p + j.val < l.length := (Nat.add_lt_add_left j.isLt p).trans_le hend
  change (build k l h).wire[questionPos k (build k l h).h e.val i.val + j.val]? = _
  rw [(build k l h).question_at e i j.val j.isLt]
  change (put (count l) (Bits.Wire.read l p (count l)))[j.val]? = l[p+j.val]?
  rw [put_read, takeBits, List.getElem?_ofFn, dite_eq_left j.isLt]
  simp only [List.getElem?_eq_getElem he, Option.getD_some]

private theorem position {h m p : ℕ} (hh : 0 < h) (hl : h+1 ≤ p)
    (hu : p < h+1 + m * stride k h) :
    ∃ e : Fin m, p = targetPos k h e.val ∨
      ∃ (i : Fin k) (j : Fin h), p = questionPos k h e.val i.val + j.val := by
  let d := stride k h
  let a := p-(h+1)
  have ha : a < m*d := by unfold a d; omega
  let e : Fin m := ⟨a/d, (Nat.div_lt_iff_lt_mul (stride_pos _ _)).mpr ha⟩
  let r := a % d
  have hp : p = targetPos k h e.val + r := by
    have := Nat.div_add_mod a d
    rw [Nat.mul_comm d] at this
    change p = h+1 + a/d*d + a%d
    have : p = h+1+a := by unfold a; omega
    omega
  refine ⟨e, ?_⟩
  by_cases hz : r = 0
  · exact Or.inl (by rw [hp, hz, add_zero])
  have hr : r < 1+k*h := Nat.mod_lt a (stride_pos _ _)
  let t := r-1
  have ht : t < k*h := by unfold t; omega
  refine Or.inr ⟨⟨t/h, (Nat.div_lt_iff_lt_mul hh).mpr ht⟩, ⟨t%h, Nat.mod_lt t hh⟩, ?_⟩
  have hd := Nat.div_add_mod t h
  rw [Nat.mul_comm h] at hd
  change p = targetPos k h e.val + 1 + t/h*h + t%h
  have : t+1 = r := by unfold t; omega
  omega

theorem wire_build (k : ℕ) (l : List Bool) (h : valid k l) :
    (build k l h).wire = l := by
  have he := build_length l h
  have hl := h.total
  obtain ⟨v,hv⟩ := has_header l (by omega)
  apply List.ext_getElem?
  intro p
  by_cases hp : p < l.length
  · by_cases hh : p < count l + 1
    · have h' : p < (header (count l)).length := by simpa [header] using hh
      rw [Game.wire]
      change (header (count l) ++ _)[p]? = _
      rw [List.getElem?_append_left h']
      exact (List.getElem?_append_left (l₂ := v) h').symm.trans (congrArg (·[p]?) hv.symm)
    · obtain ⟨e, hpos | ⟨i, j, hpos⟩⟩ :=
        position h.1 (Nat.le_of_not_gt hh) (hp.trans_eq hl)
      · rw [hpos]
        exact build_target l h e
      · rw [hpos]
        exact build_question l h e i j
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem valid_iff (k : ℕ) (l : List Bool) : valid k l ↔ ∃ s : Game k, s.wire = l := by
  constructor
  · exact fun h => ⟨build k l h, wire_build k l h⟩
  · rintro ⟨s,rfl⟩
    exact s.valid_wire

#print axioms valid_iff
end XG.RatPoly.Parse
