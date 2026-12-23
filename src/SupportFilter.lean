import SupportModel

/-! Masked wire format. The same increasing sequence of indices selects
every row and the list of binary targets. The original shape is checked
before deletion, even for columns marked false. -/
namespace XG.Support

abbrev Input := Wire.Raw × List Bool

def positions (mask : List Bool) : List ℕ :=
  (List.range mask.length).filter (fun i => mask.getD i false)

def select {α : Type} (a : α) (ids : List ℕ) (row : List α) : List α :=
  ids.map (fun j => row.getD j a)

def restrict (r : Input) : Wire.Raw :=
  let ids := positions r.2
  (r.1.1, ids.length, r.1.2.2.1, r.1.2.2.2.1.map (select 0 ids),
    select false ids r.1.2.2.2.2)

def OK (r : Input) : Prop :=
  Wire.OK r.1 ∧ r.2.length = r.1.2.1 ∧ 0 < (positions r.2).length

instance (r : Input) : Decidable (OK r) := by unfold OK; infer_instance

variable {k m n : ℕ} (q : Table k m n) (t : Targets m) (keep : Fin m → Bool)

def pack : Input := (Wire.pack q t,List.ofFn keep)

private theorem range_map (m : ℕ) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_map,List.getElem_finRange,List.getElem_range]
  rfl

theorem positions_eq : positions (List.ofFn keep) = (indices keep).map Fin.val := by
  rw [positions,List.length_ofFn,← range_map,List.filter_map,indices]
  have h : (fun i => (List.ofFn keep).getD i false) ∘ Fin.val = keep :=
    funext fun i => Wire.get_ofFn keep i false
  rw [h]

theorem select_eq {α : Type} (a : α) (f : Fin m → α) :
    select a (positions (List.ofFn keep)) (List.ofFn f) =
      List.ofFn (fun j => f (incl keep j)) := by
  rw [select,positions_eq,List.map_map]
  have h : (fun j => (List.ofFn f).getD j a) ∘ Fin.val = f :=
    funext fun i => Wire.get_ofFn f i a
  rw [h]
  exact ((List.map_ofFn (g := f) (f := (indices keep).get)).symm.trans
    (congrArg (List.map f) (List.ofFn_get _))).symm

theorem restrict_pack :
    restrict (pack q t keep) = Wire.pack (questions q keep) (targets t keep) := by
  have he : (positions (List.ofFn keep)).length = (indices keep).length := by
    rw [positions_eq,List.length_map]
  simp only [restrict,pack,Wire.pack,he,List.map_ofFn,Function.comp_def,select_eq,
    questions,targets]

theorem pack_ok (h : 0 < (indices keep).length) : OK (pack q t keep) := by
  refine ⟨Wire.pack_ok q t,List.length_ofFn,?_⟩
  change 0 < (positions (List.ofFn keep)).length
  rwa [positions_eq,List.length_map]

def mask (r : Input) (e : Fin r.1.2.1) := r.2.getD e.val false

private theorem restore {α : Type} (a : α) (l : List α) (h : l.length = m) :
    List.ofFn (fun i : Fin m => l.getD i.val a) = l := by
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  rw [List.getElem_ofFn,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  rfl

private theorem repack {r : Wire.Raw} (h : Wire.OK r) :
    Wire.pack (Wire.table r h) (Wire.target r) = r := by
  have hr : List.ofFn (fun i : Fin r.1 => List.ofFn
      (fun e : Fin r.2.1 => (Wire.table r h i e).val)) = r.2.2.2.1 := by
    apply List.ext_getElem (by rw [List.length_ofFn,h.1])
    intro i hi hj
    rw [List.getElem_ofFn]
    change List.ofFn (fun e : Fin r.2.1 => (r.2.2.2.1.getD i []).getD e.val 0) = _
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    exact restore _ _ (h.2.2.1 _ (List.getElem_mem hj))
  have ht : List.ofFn (fun e => Wire.bit (Wire.target r e)) = r.2.2.2.2 := by
    simp only [Wire.sign_target]
    exact restore _ _ h.2.1
  unfold Wire.pack
  rw [hr,ht]

theorem roundtrip {r : Input} (h : OK r) :
    pack (Wire.table r.1 h.1) (Wire.target r.1) (mask r) = r :=
  Prod.ext (repack h.1) (restore _ _ h.2.1)

theorem restrict_ok {r : Input} (h : OK r) : Wire.OK (restrict r) := by
  rw [← roundtrip h,restrict_pack]
  exact Wire.pack_ok _ _

theorem mask_nonempty {r : Input} (h : OK r) : 0 < (indices (mask r)).length := by
  have hm : List.ofFn (mask r) = r.2 := restore _ _ h.2.1
  have hp := h.2.2
  rwa [← hm,positions_eq,List.length_map] at hp

section Recursion
open Primrec

theorem positions_primrec : Primrec positions := by
  unfold positions
  simp only [List.filter_eq_foldr]
  refine list_foldr (h := fun a (z : ℕ × List ℕ) =>
    bif a.getD z.1 false then z.1 :: z.2 else z.2) (list_range.comp list_length) (const []) ?_
  exact (Primrec.cond ((list_getD false).comp fst (fst.comp snd))
    (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)).to₂

theorem select_primrec {α : Type} [Primcodable α] (a : α) : Primrec₂ (select a) := by
  unfold Primrec₂ select
  apply list_map fst
  exact ((list_getD a).comp (snd.comp fst) snd).to₂

theorem restrict_primrec : Primrec restrict := by
  let ids : Input → List ℕ := fun x => positions x.2
  have hi : Primrec ids := positions_primrec.comp snd
  have hr : Primrec fun x : Input => x.1.2.2.2.1.map (select 0 (ids x)) :=
    list_map (fst.comp (snd.comp (snd.comp (snd.comp fst))))
      ((select_primrec 0).comp (hi.comp fst) snd).to₂
  have ht : Primrec fun x : Input => select false (ids x) x.1.2.2.2.2 :=
    (select_primrec false).comp hi (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  exact (fst.comp fst).pair ((list_length.comp hi).pair
    ((fst.comp (snd.comp (snd.comp fst))).pair (hr.pair ht)))

theorem ok_primrec : PrimrecPred OK :=
  (Wire.PR.okP.comp fst).and ((Primrec.eq.comp (list_length.comp snd)
    (fst.comp (snd.comp fst))).and
      (nat_lt.comp (const 0) (list_length.comp (positions_primrec.comp snd))))

end Recursion

#print axioms roundtrip
#print axioms restrict_pack
#print axioms restrict_ok
#print axioms restrict_primrec
#print axioms ok_primrec
end XG.Support
