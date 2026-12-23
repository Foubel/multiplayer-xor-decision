import CycSearchScan
import CycBound

/-! A bounded primitive-recursive construction used to certify the
unbounded search below. The executable interface will not evaluate
the dimension cap on its inputs. -/
namespace XG.Cyclic.Code

variable {a : Raw} {w : Model}

def cap (a : Raw) : ℕ := dim a.1 a.2.1 (modulus a)

def construct (a : Raw) : Option Model :=
  if OK a then Enum.scan a 0 (cap a) else none

theorem capP : Primrec cap := by
  let f : Raw → ℕ × ℕ × ℕ := fun a => (a.1,a.2.1,modulus a)
  have hf : Primrec f := Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair PR.modulusP)
  have hp := primrec_dim.comp hf
  exact hp

theorem primrec_construct : Primrec construct := by
  unfold construct
  exact Primrec.ite PR.okP (Enum.scanP.comp .id capP) (.const none)

theorem construct_sound (hw : construct a = some w) :
    OK a ∧ w.1 ≤ cap a ∧ Positive a w := by
  unfold construct at hw
  split at hw
  · obtain ⟨_,hu,hp,_⟩ := Enum.scan_sound hw
    exact ⟨by assumption, by simpa using hu, hp⟩
  · contradiction

theorem construct_at (hw : construct a = some w) : Enum.atSize a w.1 = some w := by
  rw [construct, ite_eq_left (construct_sound hw).1] at hw
  exact Enum.scan_at_size hw

theorem construct_minimal (hw : construct a = some w) (h : OK a)
    {d : ℕ} (hd : Witness (table a h) (target a) d) : w.1 ≤ d := by
  rw [construct, ite_eq_left h] at hw
  by_contra! hlt
  have he := (Enum.scan_sound hw).2.2.2 d hd.1 hlt
  have ha := Enum.atSize_complete a h d hd
  rw [he] at ha
  contradiction

theorem construct_valid (a : Raw) (h : OK a) :
    (construct a).isSome = true ↔ Valid (table a h) (target a) := by
  let : NeZero (modulus a) := nz a h
  constructor
  · intro hm
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hm
    exact witness_valid _ _ (of_positive a h w (construct_sound hw).2.2)
  · intro hv
    obtain ⟨d,hb,hd⟩ := (bounded_witness _ _).mp hv
    rw [construct, ite_eq_left h]
    exact Enum.scan_complete a h d hd 0 (cap a) hd.1 (by rwa [Nat.zero_add])

theorem construct_iff (a : Raw) :
    (construct a).isSome = true ↔ ∃ h : OK a, Valid (table a h) (target a) := by
  constructor
  · intro hm
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hm
    have h := (construct_sound hw).1
    exact ⟨h, (construct_valid a h).mp hm⟩
  · rintro ⟨h,hv⟩
    exact (construct_valid a h).mpr hv

#print axioms primrec_construct
#print axioms construct_valid

end XG.Cyclic.Code
