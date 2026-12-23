import SupportFilter
import SizeUniform

/-! A primitive recursive decision on the code of a game and its support.
No real numbers participate in the computation. -/
namespace XG.Support
universe u

def decideRaw (r : Input) : Bool :=
  if OK r then Wire.decideRaw (restrict r) else false

private def decodeWith {A : Type} [Primcodable A] (f : A → Bool) (x : ℕ) : Bool :=
  Option.casesOn (Encodable.decode (α := A) x) false f

private theorem decodeWith_primrec {A : Type} [Primcodable A] {f : A → Bool}
    (h : Primrec f) : Primrec (decodeWith f) :=
  Primrec.option_casesOn (o := Encodable.decode (α := A))
    (g := fun (_ : ℕ) (r : A) => f r)
    Primrec.decode (.const false) (h.comp Primrec.snd).to₂

def decideCode : ℕ → Bool := decodeWith decideRaw

theorem raw_primrec : Primrec decideRaw :=
  Primrec.ite ok_primrec (Size.raw_primrec.comp restrict_primrec) (.const false)

theorem code_primrec : Primrec decideCode :=
  decodeWith_primrec raw_primrec

theorem computable_code : Computable decideCode := code_primrec.to_comp

theorem malformed {r : Input} (h : ¬OK r) : decideRaw r = false :=
  ite_eq_right h

variable {k m n : ℕ} (q : Table k m n) (t : Targets m) (keep : Fin m → Bool)

def encodeGame : ℕ := Encodable.encode (pack q t keep)

theorem code_eq (h : 0 < (indices keep).length) :
    decideCode (encodeGame q t keep) =
      Wire.decideCode (Wire.encodeGame (questions q keep) (targets t keep)) := by
  simp only [decideCode,decodeWith,encodeGame,Encodable.encodek,decideRaw,
    ite_eq_left (pack_ok q t keep h),restrict_pack,Wire.decideCode,Wire.encodeGame]

variable {keep} {p : Fin m → ℝ}

theorem decision (hp : Distribution p) (hm : Matches p keep) :
    decideCode (encodeGame q t keep) = true ↔
      Binary.Large.Effect.commutingValue.{u} q t p = 1 := by
  rw [code_eq q t keep (nonempty hp hm)]
  exact (subtable.{u} q t hp hm).1

theorem bounded (hp : Distribution p) (hm : Matches p keep) :
    Binary.Large.Effect.commutingValue.{u} q t p = 1 ↔
      ∃ d ≤ Size.dim k (indices keep).length, 0 < d ∧
        ∃ M : Binary.Factor.Strategy k n (fun _ => d),
          ∀ e, 0 < p e → M.clause q t e = 1 := by
  simp only [clause_iff q t hm,value q t hp hm]
  exact Size.bounded_factors.{u} _ _ _ (law hp hm)

theorem raw_decision {r : Input} (h : OK r) {p : Fin r.1.2.1 → ℝ}
    (hp : Distribution p) (hm : Matches p (mask r)) :
    decideRaw r = true ↔
      Binary.Large.Effect.commutingValue.{u} (Wire.table r.1 h.1) (Wire.target r.1) p = 1 := by
  have H := decision.{u} (Wire.table r.1 h.1) (Wire.target r.1) hp hm
  simpa only [decideCode,decodeWith,encodeGame,Encodable.encodek,roundtrip h] using H

/-- Every nonempty support represents at least one probability distribution. -/
theorem admissible (h : 0 < (indices keep).length) :
    ∃ p, Distribution p ∧ Matches p keep := by
  let a := ((indices keep).length : ℝ)⁻¹
  have H : 0 < ((indices keep).length : ℝ) := by exact_mod_cast h
  have ha : 0 < a := inv_pos.mpr H
  let p (i : Fin m) : ℝ := if keep i then a else 0
  refine ⟨p,⟨fun i => ?_,?_⟩,fun i => ?_⟩
  · unfold p
    split
    · exact ha.le
    · exact le_rfl
  · have hs : ∑ _j : Idx keep, a = ∑ i, p i := by
      apply Fintype.sum_of_injective (incl keep) (ordered keep).injective
      · intro i hi
        exact ite_eq_right (mt (mem_range _).mpr hi)
      · intro j
        exact (ite_eq_left ((mem_range _).mp ⟨j,rfl⟩)).symm
    rw [← hs]
    simp [Idx,a,H.ne']
  · cases h : keep i <;> simp [p,h,ha]

private theorem decodeWith_spec {A : Type} [Primcodable A] (x : ℕ) (f : A → Bool)
    (P : A → Prop) (h : ∀ a, f a = true ↔ P a) :
    decodeWith f x = true ↔ ∃ a : A, Encodable.decode x = some a ∧ P a := by
  unfold decodeWith
  cases Encodable.decode (α := A) x with
  | none => simp
  | some a => simpa using h a

/-- On arbitrary natural-number inputs, undecodable strings, malformed
tables and masks of wrong length or empty support all receive false. -/
theorem all_codes (x : ℕ) :
    decideCode x = true ↔
      ∃ (r : Input), Encodable.decode x = some r ∧
        ∃ (h : OK r) (p : Fin r.1.2.1 → ℝ), Distribution p ∧ Matches p (mask r) ∧
          Binary.Large.Effect.commutingValue.{u} (Wire.table r.1 h.1) (Wire.target r.1) p = 1 := by
  apply decodeWith_spec x decideRaw
  intro r
  constructor
  · intro hx
    have h : OK r := by
      by_contra hn
      rw [malformed hn] at hx
      exact Bool.false_ne_true hx
    obtain ⟨p,hp,hm⟩ := admissible (mask_nonempty h)
    exact ⟨h,p,hp,hm,(raw_decision.{u} h hp hm).mp hx⟩
  · rintro ⟨h,p,hp,hm,hv⟩
    exact (raw_decision.{u} h hp hm).mpr hv

/-- Uniform decision for complete binary XOR games with zero weights.
Only the table, targets and support mask are encoded. -/
theorem certificate :
    Primrec decideCode ∧
    ∀ {k m n} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ) (keep : Fin m → Bool),
      (∀ e, 0 ≤ p e) → (∑ e, p e) = 1 → (∀ e, keep e = true ↔ 0 < p e) →
      let q' := questions q keep
      let t' := targets t keep
      let p' := weights p keep
      Law p' ∧
      Binary.Large.Effect.commutingValue.{u} q t p =
        Binary.Large.Effect.commutingValue.{u} q' t' p' ∧
      decideCode (encodeGame q t keep) = Wire.decideCode (Wire.encodeGame q' t') ∧
      (decideCode (encodeGame q t keep) = true ↔
        Binary.Large.Effect.commutingValue.{u} q t p = 1) ∧
      (Binary.Large.Effect.commutingValue.{u} q t p = 1 ↔
        1 ∈ Binary.Large.Effect.outcomes.{u} q t p) ∧
      (Binary.Large.Effect.commutingValue.{u} q t p = 1 ↔
        ∃ d : Fin k → ℕ, (∀ i, 0 < d i) ∧
          ∃ M : Binary.Factor.Strategy k n d, ∀ e, 0 < p e → M.clause q t e = 1) := by
  refine ⟨code_primrec,?_⟩
  intro k m n q t p keep hn hs hm
  have hp : Distribution p := ⟨hn,hs⟩
  exact ⟨law hp hm,value.{u} q t hp hm,code_eq q t keep (nonempty hp hm),
    decision.{u} q t hp hm,(subtable.{u} q t hp hm).2.1,threshold.{u} q t hp⟩

#print axioms decideCode
#print axioms code_primrec
#print axioms computable_code
#print axioms bounded
#print axioms all_codes
#print axioms certificate
end XG.Support
