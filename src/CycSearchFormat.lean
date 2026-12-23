import CycSearchCore

/-! The precise shape of the returned untyped model. The colouring
entries are canonical residues, in the order of the enumeration
of all vectors, with no omission and no repetition. -/
namespace XG.Cyclic.Code
open Wire (Vec vec in_vec tuples points display sw sw_display)

namespace Enum

theorem color_fixed (r : ℕ) {b : Option ℕ} (h : b ∈ colors r) :
    b.map (fun x => x % r) = b := by
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact congrArg some (Nat.mod_eq_of_lt (List.mem_range.mp hx))

theorem recover_keys (a : Raw) {vs : List Vec} (hv : vs.Nodup) {c : Paint}
    (hc : c ∈ paints (modulus a) vs) :
    vs.map (fun v => (v,ink a c v)) = c := by
  induction vs generalizing c with
  | nil =>
    simp [paints] at hc
    simp [hc]
  | cons v vs ih =>
    rw [List.nodup_cons] at hv
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    rw [List.map_cons]
    refine congrArg₂ List.cons ?_ (Eq.trans ?_ (ih hv.2 hp))
    · simp [ink,value,List.lookup_cons_self,color_fixed _ hb]
    · apply List.map_congr_left
      intro u hu
      have ne : u ≠ v := by
        intro e
        rw [e] at hu
        exact hv.1 hu
      simp only [ink,value,List.lookup_cons,show (u == v) = false by simp [ne]]

theorem recover_paints (a : Raw) {d k : ℕ} (hd : 0 < d) {c : Paint}
    (hc : c ∈ paints (modulus a) (tuples d k)) :
    view hd (inkAt (k := k) (r := modulus a) c) = c := by
  refine Eq.trans ?_ (recover_keys a (Size.Enum.tuples_nodup d k) hc)
  rw [view, points, List.map_map]
  apply List.map_congr_left
  intro v hv
  obtain ⟨x,rfl⟩ := in_vec hv
  let y : Fin k → Fin d := fun i =>
    ⟨(vec x).getD i.val 0 % d, Nat.mod_lt _ hd⟩
  have ey : y = x := by
    funext i
    apply Fin.ext
    exact (congrArg (· % d) (Wire.get_ofFn (fun j => (x j).val) i 0)).trans
      (Nat.mod_eq_of_lt (x i).isLt)
  change (vec y,(inkAt (r := modulus a) c y).map ZMod.val) = _
  rw [ey,ink_recover]

theorem atSize_tables {a : Raw} {d : ℕ} {w : Model} (hw : atSize a d = some w) :
    w.2.1 ∈ Size.Enum.moves (base a) d ∧
    w.2.2 ∈ paints (modulus a) (tuples d a.1) := by
  obtain ⟨l,s,m,he,hs,_⟩ := List.findSome?_eq_some_iff.mp hw
  unfold trial at hs
  split at hs
  · obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨he.symm ▸ List.mem_append_right _ List.mem_cons_self, List.mem_of_find?_eq_some hc⟩
  · contradiction

end Enum

variable {a : Raw} {w : Model}

theorem extract_sound (hw : extract a = some w) :
    OK a ∧ w.1 ≤ cap a ∧ Positive a w := by
  rw [extract_eq] at hw
  exact construct_sound hw

theorem extract_minimal (hw : extract a = some w) (h : OK a)
    {d : ℕ} (hd : Witness (table a h) (target a) d) : w.1 ≤ d := by
  rw [extract_eq] at hw
  exact construct_minimal hw h hd

theorem extract_canonical (hw : extract a = some w) (hp : Positive a w) :
    display (switches a w hp) = w.2.1 ∧
    view hp.1 (inkAt (k := a.1) (r := modulus a) w.2.2) = w.2.2 := by
  rw [extract_eq] at hw
  obtain ⟨hs,hc⟩ := Enum.atSize_tables (construct_at hw)
  refine ⟨?_,Enum.recover_paints a hp.1 hc⟩
  obtain ⟨f,he⟩ := Size.Enum.moves_as_switch (base a) hs
  have hf : switches a w hp = f := by
    funext i x b
    apply Fin.ext
    change sw w.2.1 i x b = _
    rw [← he]
    exact sw_display f i x b
  rw [hf]
  exact he

theorem ink_marked (a : Raw) (h : OK a) (w : Model) (hp : Positive a w) :
    Marked (table a h) (target a) (switches a w hp) (inkAt w.2.2) :=
  (painted_iff a h (s := w.2.1) (f := switches a w hp) (c := w.2.2)
    (g := inkAt w.2.2) (fun _ _ _ => rfl) (fun x => (ink_recover a _ x).symm)).mp hp.2.2

/-- Each return is the exact encoding of a least-dimensional marked model. -/
theorem extract_typed (hw : extract a = some w) :
    ∃ (h : OK a) (d : ℕ) (hd : 0 < d) (f : Switch a.1 a.2.2.1 d)
      (g : Mark a.1 d (modulus a)),
      w = (d,display f,view hd g) ∧ d ≤ cap a ∧ Period (modulus a) f ∧
      Marked (table a h) (target a) f g ∧
      ∀ e, Witness (table a h) (target a) e → d ≤ e := by
  obtain ⟨h,hu,hp⟩ := extract_sound hw
  obtain ⟨hs,hc⟩ := extract_canonical hw hp
  exact ⟨h,w.1,hp.1,switches a w hp,inkAt w.2.2,by rw [hs,hc],hu,
    switches_period a w hp,ink_marked a h w hp,fun _ => extract_minimal hw h⟩

#print axioms extract_typed
end XG.Cyclic.Code
