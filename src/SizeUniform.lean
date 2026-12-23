import SizeWitness
import SizeSearch

/-! Primitive recursiveness, uniformly in the arity, and production of
a finite certificate. Minimality is among signed permutation witnesses,
not among arbitrary quantum strategies. -/
namespace XG.Size
open Wire Primrec

def construct (r : Raw) : Option Model := produce r (dim r.1 r.2.1)

theorem primrec_construct : Primrec construct :=
  primrec_produce.comp .id (primrec_dim.comp .fst (Primrec.fst.comp .snd))

theorem bounded_eq (r : Raw) : (construct r).isSome = decideRaw r := by
  by_cases hr : OK r
  · apply Bool.eq_iff_iff.mpr
    change search _ _ = true ↔ _
    rw [search_spec]
    apply Iff.trans _ (answer_iff lifting.total r hr).symm
    exact ⟨fun ⟨_,h⟩ => (bounded_witness _ _).mpr h, fun h => ⟨hr,(bounded_witness _ _).mp h⟩⟩
  · simp [construct,(malformed hr _).1,decideRaw,solve,hr]

theorem raw_primrec : Primrec decideRaw :=
  (Primrec.option_isSome.comp primrec_construct).of_eq bounded_eq

theorem code_primrec : Primrec decideCode :=
  Primrec.option_casesOn (o := Encodable.decode (α := Raw))
    (g := fun (_ : ℕ) (r : Raw) => decideRaw r)
    Primrec.decode (.const false) (raw_primrec.comp Primrec.snd).to₂

variable {k m n : ℕ} (q : Table k m n) (t : Targets m)

theorem construct_spec :
    decideCode (encodeGame q t) = true ↔
      ∃ w, construct (pack q t) = some w ∧ Positive (pack q t) w ∧
        w.1 ≤ dim k m ∧ Witness q t w.1 ∧ ∀ d, Witness q t d → w.1 ≤ d := by
  rw [code_eq, ← solve_pack q t decideXor]
  change decideRaw _ = true ↔ _
  rw [← bounded_eq]
  change search (pack q t) (dim k m) = true ↔ _
  rw [produce_spec]
  constructor
  · rintro ⟨h,w,hw,hp,hb,hx,hmin⟩
    rw [table_pack,target_pack] at hx hmin
    exact ⟨w,hw,hp,hb,hx,hmin⟩
  · rintro ⟨w,hw,hp,hb,hx,hmin⟩
    exact ⟨pack_ok q t,w,hw,hp,hb,by rw [table_pack,target_pack]; exact hx,
      by rw [table_pack,target_pack]; exact hmin⟩

universe u

theorem construct_factors (p : Fin m → ℝ) (hp : Law p) :
    Binary.Large.Effect.commutingValue.{u} q t p = 1 ↔
    ∃ w, construct (pack q t) = some w ∧ Positive (pack q t) w ∧
      w.1 ≤ dim k m ∧ Witness q t w.1 ∧
      (∀ d, Witness q t d → w.1 ≤ d) ∧
      (0 < w.1 ∧ ∃ M : Binary.Factor.Strategy k n (fun _ => w.1),
        ∀ j, M.clause q t j = 1) := by
  obtain ⟨_,_,_,_,_,_,fin⟩ := main_results.{u}
  rw [← (fin q t p hp).1,construct_spec]
  exact ⟨fun ⟨w,a,b,c,d,e⟩ => ⟨w,a,b,c,d,e,witness_factors _ _ d⟩,
    fun ⟨w,a,b,c,d,e,_⟩ => ⟨w,a,b,c,d,e⟩⟩

#print axioms construct
#print axioms code_primrec
#print axioms construct_factors
end XG.Size
