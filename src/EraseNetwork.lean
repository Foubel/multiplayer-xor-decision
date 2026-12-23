import EraseCertificate
import LiftTwo

/-! Exponent queries for pointed tables, at arbitrary rank.
The variable w encodes the requested integral vector. -/
namespace XG.Marked
open XG.LiftRun (Raw Letters diff_first Legal source)
open XG.Lat.Query (vector represent represent_exact)
open XG.Wire (Word erase)
variable {k m n : ℕ} (q : Table k m n) (w z : Letters m)

theorem two_iff :
    (∃ v, Solves q 2 w v) ↔ vector w ∈ Pointed.lattice (Pointed.exactWord q) := by
  constructor
  · rintro ⟨v,hv,he⟩
    refine ⟨FreeGroup.mk w*(FreeGroup.mk v)⁻¹,fun i => ?_,?_⟩
    · rw [map_mul,map_inv,he,mul_inv_cancel]
    · rw [map_mul,map_inv,(diff_first _).mp hv,inv_one,mul_one]
      rfl
  · rintro ⟨z',hz,he⟩
    have H : exponents _ z' = exponents _ (FreeGroup.mk w) :=
      congrArg Multiplicative.ofAdd he
    refine ⟨(FreeGroup.mk w*z'⁻¹).toWord,?_⟩
    rw [Solves,FreeGroup.mk_toWord,diff_first,map_mul,map_inv,H,mul_inv_cancel]
    refine ⟨rfl,fun i => ?_⟩
    rw [map_mul,map_inv,hz i,inv_one,mul_one]

def IsRepresentative (a : Raw) (u : Word) : Prop :=
  Legal a u ∧ Matches a (source a ++ FreeGroup.invRev u)
instance (a : Raw) (u : Word) : Decidable (IsRepresentative a u) := by
  unfold IsRepresentative
  infer_instance

theorem representative_iff :
    IsRepresentative (input q 2 w) (z.map erase) ↔
      Pointed.exactWord q (FreeGroup.mk z) ∧ vector z = vector w := by
  have E : source (input q 2 w) ++ FreeGroup.invRev (z.map erase) =
      (w ++ FreeGroup.invRev z).map erase := by
    change w.map erase ++ _ = _
    simp [FreeGroup.invRev,List.map_reverse,List.map_map,Function.comp_def,erase]
  unfold IsRepresentative
  refine Iff.trans (and_iff_right (LiftRun.legal_map (input q 2 w) z)) ?_
  rw [E,
    matches_iff q 2 w le_rfl, Solves, ←FreeGroup.mul_mk, ←FreeGroup.inv_mk,
    diff_first,map_mul,map_inv,mul_inv_eq_one]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨fun i => ?_, congrArg Multiplicative.toAdd h.symm⟩
    specialize h' i
    rwa [map_mul,map_inv,mul_eq_left,inv_eq_one] at h'
  · rintro ⟨h,h'⟩
    refine ⟨congrArg Multiplicative.ofAdd h'.symm,fun i => ?_⟩
    rw [map_mul,map_inv,h i,inv_one,mul_one]

theorem check_two : check (input q 2 w) = true ↔ ∃ z, IsRepresentative (input q 2 w) z := by
  rw [check_input q 2 w le_rfl,two_iff]
  constructor
  · rintro ⟨u,hu,he⟩
    refine ⟨_,(representative_iff q w u.toWord).mpr ?_⟩
    rw [vector,FreeGroup.mk_toWord]
    exact ⟨hu,he⟩
  · rintro ⟨u,hu⟩
    let v := LiftRun.typed _ hu.1
    have he : v.map erase = u := LiftRun.erase_typed _ hu.1
    have H := (representative_iff q w v).mp ((congrArg _ he).mpr hu)
    exact ⟨_,H⟩

#print axioms check_two
end XG.Marked
