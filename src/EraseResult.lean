import EraseProgram
import EraseGroup
import EraseInput

/-! No assumption that the table has no erasures. The encoded program
rejects invalid raw inputs. Length is in the original pointed alphabet. -/
namespace XG.Marked
open XG.LiftRun (Letters Raw typed erase_typed legal_map good_pack canonical_iff viaCode)
open XG.Wire (Word erase)
variable {k m n : ℕ} (q : Table k m n) (t : ℕ) (w : Letters m)

theorem matches_iff (ht : 2 ≤ t) (v : Letters m) :
    Matches (input q t w) (v.map erase) ↔ Solves q t w v := by
  unfold Matches
  refine Iff.trans (and_iff_right (legal_map (input q t w) v)) ?_
  rw [grow_input, ←wrap_raw,
      good_pack (grow q) t _ ht, solves_iff]

theorem has_input (ht : 2 ≤ t) : Has (input q t w) ↔ ∃ v, Solves q t w v := by
  rw [has_iff]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨typed _ hv.1, (matches_iff q t w ht _).mp ?_⟩
    exact (congrArg (Matches (input q t w)) (erase_typed (input q t w) hv.1)).mpr hv
  · rintro ⟨v,hv⟩
    exact ⟨_,(matches_iff q t w ht _).mpr hv⟩

theorem check_input (ht : 2 ≤ t) :
    check (input q t w) = true ↔ ∃ v, Solves q t w v := by
  rw [check_solve, ite_eq_left (valid_input q t w ht), grow_input]
  exact (LiftRun.correct (grow q) t (wrap w) ht).1.trans (exists_iff q t w).symm

theorem can_seek (a : Raw) (h : check a = true) : Has a := by
  have ha : Valid a := by
    by_contra hn
    simp [check,hn] at h
  obtain ⟨k,m,n,b,d,v,ht,rfl⟩ := (valid_iff a).mp ha
  exact (has_input b d v ht).mpr ((check_input b d v ht).mp h)

def solve := extract can_seek
def solveCode := viaCode solve

theorem computable_solve : Computable solve := extractC can_seek

theorem computable_code : Computable solveCode :=
  LiftRun.viaCode_computable computable_solve

theorem code_eq (a : Raw) : solveCode (Encodable.encode a) = solve a := by
  rw [solveCode,viaCode,(canonical_iff _ a).mpr rfl]

theorem code_domain (x : ℕ) :
    (solveCode x).isSome = true ↔ ∃ (k m n : ℕ) (q : Table k m n) (t : ℕ) (w : Letters m),
      Encodable.encode (input q t w) = x ∧ 2 ≤ t ∧ ∃ v, Solves q t w v := by
  constructor
  · intro hx
    unfold solveCode viaCode at hx
    cases he : LiftRun.canonical (α := Raw) x with
    | none => rw [he] at hx; contradiction
    | some a =>
      rw [he] at hx
      have ha : check a = true := (accepted can_seek a).symm.trans hx
      have hv : Valid a := by
        by_contra hn
        simp [check,hn] at ha
      obtain ⟨k,m,n,b,d,u,hd,rfl⟩ := (valid_iff a).mp hv
      exact ⟨_,_,_,b,d,u,(canonical_iff _ _).mp he,hd,(check_input b d u hd).mp ha⟩
  · rintro ⟨k,m,n,b,d,u,rfl,hd,h⟩
    rw [code_eq,solve,accepted,check_input b d u hd]
    exact h

def Optimal (v : Letters m) : Prop :=
  Solves q t w v ∧ FreeGroup.reduce v = v ∧
  ∀ u, Solves q t w u → v.length ≤ u.length

theorem optimal (ht : 2 ≤ t) {u : Word} (h : solve (input q t w) = some u) :
    ∃ v : Letters m, v.map erase = u ∧ Optimal q t w v := by
  unfold solve extract at h
  split at h
  · rename_i hyes
    rw [← Option.some.inj h]
    let a := input q t w
    have H := seek_spec a (can_seek a hyes)
    let v : Letters m := typed a H.1.1
    have he : v.map erase = seek a (can_seek a hyes) := erase_typed a H.1.1
    have hv : Solves q t w v := by
      rw [← matches_iff q t w ht v,he]
      exact H.1
    have hmin (z : Letters m) (hz : Solves q t w z) : v.length ≤ z.length := by
      have e := H.2 _ ((matches_iff q t w ht z).mpr hz)
      rwa [← he,List.length_map,List.length_map] at e
    refine ⟨v,he,hv,?_,hmin⟩
    apply FreeGroup.reduce.red.sublist.eq_of_length
    refine le_antisymm FreeGroup.reduce.red.length_le (hmin _ ?_)
    rw [Solves,← FreeGroup.toWord_mk,FreeGroup.mk_toWord]
    exact hv
  · contradiction

end XG.Marked
