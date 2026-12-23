import SizeSearchScan

/-!
Primitive recursive search for a finite positive certificate. Malformed
inputs are rejected before enumeration. If successful, the raw output
contains both tables and the least possible witness dimension.
-/

namespace XG.Size
open Wire

def produce (r : Raw) (cap : ℕ) : Option Model :=
  if OK r then Enum.scan r 0 cap else none

def search (r : Raw) (cap : ℕ) : Bool := (produce r cap).isSome

theorem primrec_produce : Primrec₂ produce := by
  unfold Primrec₂ produce
  exact Primrec.ite (PR.okP.comp .fst) Enum.scanP (.const none)

theorem primrec_search : Primrec₂ search :=
  Primrec.option_isSome.comp₂ primrec_produce

theorem malformed {r : Raw} (h : ¬ OK r) (cap : ℕ) :
    produce r cap = none ∧ search r cap = false := by
  simp [search,produce,h]

theorem produce_sound {r : Raw} {cap : ℕ} {w : Model} (hw : produce r cap = some w) :
    OK r ∧ w.1 ≤ cap ∧ Positive r w := by
  by_cases h : OK r
  · rw [produce,ite_eq_left h] at hw
    obtain ⟨_,hu,hp,_⟩ := Enum.scan_sound hw
    exact ⟨h, by simpa using hu, hp⟩
  · rw [(malformed h cap).1] at hw
    contradiction

theorem produce_minimal {r : Raw} {cap : ℕ} {w : Model} (hw : produce r cap = some w)
    (h : OK r) {d : ℕ} (hd : Witness (table r h) (target r) d) : w.1 ≤ d := by
  rw [produce,ite_eq_left h] at hw
  by_contra! hlt
  have he := (Enum.scan_sound hw).2.2.2 d hd.1 hlt
  have ha := Enum.atSize_complete r h d hd
  rw [he] at ha
  contradiction

theorem produce_complete (r : Raw) (h : OK r) {d cap : ℕ} (hu : d ≤ cap)
    (hd : Witness (table r h) (target r) d) :
    ∃ w, produce r cap = some w := by
  rw [← Option.isSome_iff_exists,produce,ite_eq_left h]
  exact Enum.scan_complete r h d hd 0 cap hd.1 (by simpa)

theorem search_spec (r : Raw) (cap : ℕ) :
    search r cap = true ↔ ∃ h : OK r, ∃ d ≤ cap, Witness (table r h) (target r) d := by
  rw [search,Option.isSome_iff_exists]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨h,hu,hp⟩ := produce_sound hw
    exact ⟨h,w.1,hu,of_positive r h w hp⟩
  · rintro ⟨h,d,hu,hd⟩
    exact produce_complete r h hu hd

theorem produce_spec (r : Raw) (cap : ℕ) :
    search r cap = true ↔
      ∃ (h : OK r) (w : Model), produce r cap = some w ∧ Positive r w ∧ w.1 ≤ cap ∧
        Witness (table r h) (target r) w.1 ∧
        ∀ d, Witness (table r h) (target r) d → w.1 ≤ d := by
  rw [search,Option.isSome_iff_exists]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨h,hu,hp⟩ := produce_sound hw
    exact ⟨h,w,hw,hp,hu,of_positive r h w hp,fun _ => produce_minimal hw h⟩
  · rintro ⟨_,w,hw,_⟩
    exact ⟨w,hw⟩

theorem search_pack {k m n : ℕ} (q : Table k m n) (t : Targets m) (cap : ℕ) :
    search (pack q t) cap = true ↔ ∃ d ≤ cap, Witness q t d := by
  rw [search_spec]
  constructor
  · rintro ⟨h,d,hu,hd⟩
    rw [table_pack,target_pack] at hd
    exact ⟨d,hu,hd⟩
  · rintro ⟨d,hu,hd⟩
    exact ⟨pack_ok q t,d,hu,by rw [table_pack,target_pack]; exact hd⟩

end XG.Size

