import WirePrimNegative
import WirePrimPositive
import AugDetector

/-! A machine-independent proof of computability. The witness language
contains arbitrary lists, including malformed ones. The verification of
these words and models is primitive recursive. Only the final dovetail
uses unbounded search. No coefficient from a probability law is encoded. -/
namespace XG.Wire

abbrev PairCert := Word × Model

def inspectCert (r : Raw) (w : PairCert) : Option Bool :=
  if OK r then
    if Negative r w.1 then some false else
      if Positive r w.2 then some true else none
  else some false

theorem primitive_check : Primrec₂ inspectCert := by
  unfold Primrec₂ inspectCert
  exact Primrec.ite (PR.okP.comp .fst)
    (Primrec.ite (PR.negativeP.comp .fst (.comp Primrec.fst .snd)) (.const (some false))
      (Primrec.ite (PR.positiveP.comp .fst (.comp Primrec.snd .snd)) (.const (some true))
        (.const none))) (.const (some false))

def candidate (i : ℕ) : PairCert := (Encodable.decode (α := PairCert) i).getD default

theorem candidate_surj (w : PairCert) : candidate (Encodable.encode w) = w := by
  simp [candidate]

def attempt (r : Raw) (i : ℕ) : Option Bool := inspectCert r (candidate i)

theorem primitive_attempt : Primrec₂ attempt :=
  Primrec.to₂ (primitive_check.comp Primrec.fst
    ((Primrec.option_getD_default.comp Primrec.decode).comp Primrec.snd))

variable (h : Search.Total) (r : Raw)

theorem answer_iff (hr : OK r) :
    solve (Search.algorithm h) r = true ↔ Valid (table r hr) (target r) := by
  rw [solve,dite_eq_left hr]
  exact AugReview.run_iff_valid _ _ _

theorem check_sound (w : PairCert) {b : Bool} (hb : b ∈ inspectCert r w) :
    solve (Search.algorithm h) r = b := by
  by_cases hr : OK r
  · rw [inspectCert,ite_eq_left hr] at hb
    by_cases hn : Negative r w.1
    · have hnot := (negative_exists r hr).mp ⟨_,hn⟩
      simp only [ite_eq_left hn,Option.mem_def,Option.some.injEq] at hb
      rw [← hb]
      exact Bool.eq_false_iff.mpr (mt (answer_iff h r hr).mp hnot)
    · rw [ite_eq_right hn] at hb
      by_cases hp : Positive r w.2
      · obtain ⟨d,hd⟩ := (positive_exists r hr).mp ⟨_,hp⟩
        simp only [ite_eq_left hp,Option.mem_def,Option.some.injEq] at hb
        rw [← hb]
        exact (answer_iff h r hr).mpr (AugReview.witness_valid _ _ hd)
      · simp [hp] at hb
  · simp [inspectCert,hr] at hb
    simp [solve,hr,hb]

theorem check_exists (h0 : Search.Total) (r : Raw) :
    ∃ i b, b ∈ attempt r i := by
  obtain ⟨w,b,hb⟩ : ∃ w b, b ∈ inspectCert r w := by
    by_cases hr : OK r
    · by_cases hv : Valid (table r hr) (target r)
      · have hy := (Search.run_spec _ _ (h0 (table r hr) (target r))).2 hv
        obtain ⟨w,hw⟩ := (positive_exists r hr).mpr
          ((Search.run_spec _ _ (h0 (table r hr) (target r))).1 hy)
        have hn : ¬Negative r [] := fun hn => (negative_exists r hr).mp ⟨_,hn⟩ hv
        exact ⟨([],w),true,by simp [inspectCert,hr,hn,hw]⟩
      · obtain ⟨l,hl⟩ := (negative_exists r hr).mpr hv
        exact ⟨(l,default),false,by simp [inspectCert,hr,hl]⟩
    · exact ⟨default,false,by simp [inspectCert,hr]⟩
  exact ⟨Encodable.encode w,b,by simpa only [attempt,candidate_surj] using hb⟩

theorem compute (h0 : Search.Total) : Computable (solve (Search.algorithm h0)) := by
  apply (Partrec.rfindOpt primitive_attempt.to_comp).of_eq_tot
  intro r
  have hd := Nat.rfindOpt_dom.mpr (check_exists h0 r)
  have he := Part.get_mem hd
  obtain ⟨i,hi⟩ := Nat.rfindOpt_spec he
  rw [check_sound h0 r (candidate i) hi]
  exact he

#print axioms primitive_attempt
#print axioms compute

end XG.Wire
