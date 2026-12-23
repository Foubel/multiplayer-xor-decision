import LatWord

/-! A separating character is itself checked by a finite game.
Its verification does not require the exponent lattice as an input. -/
namespace XG.Lat.Query
open Cyclic.Code
open Wire (Word Vec erase)
variable {k m n r : ℕ}

def retarget (a : Raw) (r : ℕ) (v : Vec) : Raw :=
  (a.1,a.2.1,a.2.2.1,r,a.2.2.2.2.1,v)

def gives (a : Data) (r : ℕ) (v : Vec) : Bool :=
  let b := retarget a.1 r v
  (total b a.2 % r != 0) && decideRaw b

def entriesOf (t : Fin m → ZMod r) := List.ofFn (fun e => (t e).val)

theorem entries_mem [NeZero r] (t : Fin m → ZMod r) :
    entriesOf t ∈ Wire.tuples r m :=
  Wire.vec_in fun i => ⟨(t i).val,ZMod.val_lt _⟩

theorem mem_entries [NeZero r] {v : Vec} (hv : v ∈ Wire.tuples r m) :
    ∃ t : Fin m → ZMod r, entriesOf t = v := by
  obtain ⟨p,rfl⟩ := Wire.in_vec hv
  refine ⟨fun i => (p i).val,?_⟩
  simp only [entriesOf,Wire.vec,ZMod.val_natCast,Nat.mod_eq_of_lt (p _).isLt]

theorem retarget_entries (a : Raw) (h : Cyclic.Code.OK a) (t : Fin a.2.1 → ZMod r) :
    retarget a r (entriesOf t) = pack (table a h) t :=
  congrArg (fun z => retarget z r (entriesOf t)) (pack_table a h).symm

theorem check_iff (b : Raw) (hb : Cyclic.Code.OK b) (u : List (Fin b.2.1 × Bool)) :
    ((total b (u.map erase) % modulus b != 0) && decideRaw b) = true ↔
      (∑ e, vector u e • target b e ≠ 0) ∧ Cyclic.Valid (table b hb) (target b) := by
  rw [Bool.and_eq_true,bne_iff_ne,raw_valid _ hb]
  have hs := total_score b hb u
  rw [Cyclic.score_counts] at hs
  rw [ne_eq,← Nat.dvd_iff_mod_eq_zero,← ZMod.natCast_eq_zero_iff,hs]
  rfl

theorem gives_iff (a : Raw) (h : Cyclic.Code.OK a) (u : List (Fin a.2.1 × Bool))
    (hr : 2 ≤ r) (t : Fin a.2.1 → ZMod r) :
    gives (a,u.map erase) r (entriesOf t) = true ↔
      (∑ e, vector u e • t e ≠ 0) ∧ Cyclic.Valid (table a h) t := by
  let : NeZero r := ⟨by omega⟩
  change ((total (retarget a r (entriesOf t)) (u.map erase) % r != 0) &&
    decideRaw (retarget a r (entriesOf t))) = true ↔ _
  rw [retarget_entries a h]
  have e := check_iff _ (pack_ok (table a h) t hr) u
  rw [target_pack,table_pack] at e
  exact e

def separator (a : Data) (r : ℕ) : Option Vec :=
  (Wire.tuples r a.1.2.1).find? (gives a r)

theorem separator_sound {a : Raw} (h : Cyclic.Code.OK a) {u : List (Fin a.2.1 × Bool)}
    (hr : 2 ≤ r) {v : Vec} (hv : separator (a,u.map erase) r = some v) :
    ∃ t : Fin a.2.1 → ZMod r, entriesOf t = v ∧ (∑ e, vector u e • t e ≠ 0) ∧
      Cyclic.Valid (table a h) t := by
  let : NeZero r := ⟨by omega⟩
  obtain ⟨t,rfl⟩ := mem_entries (List.mem_of_find?_eq_some hv)
  exact ⟨t,rfl,(gives_iff a h u hr t).mp (List.find?_some hv)⟩

theorem separator_complete {a : Raw} (h : Cyclic.Code.OK a) {u : List (Fin a.2.1 × Bool)}
    (hr : 2 ≤ r) {t : Fin a.2.1 → ZMod r} (ht : Cyclic.Valid (table a h) t)
    (hu : ∑ e, vector u e • t e ≠ 0) :
    (separator (a,u.map erase) r).isSome = true := by
  let : NeZero r := ⟨by omega⟩
  rw [separator,List.find?_isSome]
  exact ⟨_,entries_mem t,(gives_iff _ h u hr t).mpr ⟨hu,ht⟩⟩

theorem missing_iff (a : Raw) (h : Cyclic.Code.OK a) (u : List (Fin a.2.1 × Bool)) :
    (∃ d, (separator (a,u.map erase) (d+2)).isSome = true) ↔
      vector u ∉ relations (table a h) := by
  constructor
  · rintro ⟨d,hd⟩ hx
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨t,_,hu,ht⟩ := separator_sound h (by omega) hv
    exact hu ((on_relations _ _).mpr ht _ hx)
  · intro hn
    obtain ⟨s,hs,t,ht,hx⟩ := separate _ _ hn
    refine ⟨s-2,?_⟩
    rw [Nat.sub_add_cancel hs]
    exact separator_complete h hs ((on_relations _ _).mp ht) hx

end XG.Lat.Query
