import BWHCancelBasic
import WirePrimNegative

/-! Reading signed words on the wire and verifying unsigned certificates.
The verifier rejects malformed arrays and out-of-range clause indices. -/
namespace XG.BWH
open Cayley.Word

variable {k m n : ℕ}

theorem refuted_at_iff (q : Table k m n) (t : Targets m) (d : ℕ) :
    Search.Refuted q t d ↔ ∃ l, l.length = d ∧ Refutes q t l := by
  constructor
  · rintro ⟨a,ha,hs⟩
    exact ⟨(List.ofFn a).map Prod.fst, by simp, erase_signs q t _ ha hs⟩
  · rintro ⟨l,rfl,h⟩
    obtain ⟨u,rfl,hu⟩ := (signed_iff q t l).mp h
    rw [List.length_map]
    refine ⟨u.get, ?_⟩
    rw [List.ofFn_get]
    exact hu

theorem orient_val (s : Bool) (l : List (Fin m)) :
    orient s (l.map Fin.val) = (orient s l).map Wire.erase := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, orient, orient, ih, List.map_cons]
    rfl

variable (r : Wire.Raw) (hr : Wire.OK r)

theorem negative_orient (s : Bool) (l : List (Fin r.2.1)) :
    Wire.Negative r (orient s (l.map Fin.val)) ↔
      Refutes (Wire.table r hr) (Wire.target r) l := by
  rw [orient_val, Wire.negative_iff r hr]
  exact (alternating_iff _ _ _ _).symm

theorem of_negative {u : Wire.Word} (hu : Wire.Negative r u) :
    ∃ l, l.map Fin.val = u.map Prod.fst ∧ Refutes (Wire.table r hr) (Wire.target r) l := by
  obtain ⟨v,rfl⟩ := Wire.lift_list u hu.1
  obtain ⟨he,hs⟩ := (Wire.negative_iff r hr v).mp hu
  refine ⟨v.map Prod.fst, ?_, erase_signs _ _ _ he hs⟩
  simp only [List.map_map]
  rfl

/-- Only indices of clauses are supplied. The signs are generated here. -/
def Checks (r : Wire.Raw) (l : List ℕ) : Prop :=
  Wire.OK r ∧ Wire.Negative r (orient true l)

instance (l : List ℕ) : Decidable (Checks r l) := by
  unfold Checks
  infer_instance

theorem checks_iff (l : List ℕ) :
    Checks r l ↔ ∃ v, v.map Fin.val = l ∧ Refutes (Wire.table r hr) (Wire.target r) v := by
  constructor
  · rintro ⟨_,h⟩
    simpa only [forget_orient] using of_negative r hr h
  · rintro ⟨v,rfl,h⟩
    exact ⟨hr, (negative_orient r hr true v).mpr h⟩

theorem checks_pack (q : Table k m n) (t : Targets m) (l : List ℕ) :
    Checks (Wire.pack q t) l ↔ ∃ v, v.map Fin.val = l ∧ Refutes q t v := by
  have h := checks_iff (Wire.pack q t) (Wire.pack_ok q t) l
  rw [Wire.table_pack, Wire.target_pack] at h
  exact h

theorem negative_pack (q : Table k m n) (t : Targets m) (s : Bool) (l : List (Fin m)) :
    Wire.Negative (Wire.pack q t) (orient s (l.map Fin.val)) ↔ Refutes q t l := by
  have h := negative_orient (Wire.pack q t) (Wire.pack_ok q t) s l
  rw [Wire.table_pack, Wire.target_pack] at h
  exact h

open Primrec

private theorem bothP : Primrec (fun l : List ℕ => (orient true l, orient false l)) := by
  let f := fun (x : ℕ) (u : Wire.Word × Wire.Word) => ((x,true) :: u.2, (x,false) :: u.1)
  have he (l : List ℕ) : l.foldr f ([],[]) = (orient true l, orient false l) := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.foldr_cons, ih]; rfl
  refine Primrec.of_eq ?_ he
  refine Primrec.list_foldr (h := fun _ p => f p.1 p.2) Primrec.id (const ([],[])) ?_
  exact ((list_cons.comp ((fst.comp snd).pair (const true)) (snd.comp (snd.comp snd))).pair
    (list_cons.comp ((fst.comp snd).pair (const false)) (fst.comp (snd.comp snd)))).to₂

theorem orient_primrec : Primrec (orient (X := ℕ) true) :=
  fst.comp bothP

theorem checks_primrec : PrimrecRel Checks := by
  change PrimrecPred (fun z : Wire.Raw × List ℕ => Checks z.1 z.2)
  exact .and (Wire.PR.okP.comp fst) (Wire.PR.negativeP.comp fst (orient_primrec.comp snd))

#print axioms refuted_at_iff
#print axioms checks_pack
#print axioms checks_primrec

end XG.BWH
