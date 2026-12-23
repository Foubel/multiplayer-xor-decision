import CycSearchEnum

/-!
Ascending bounded search. The execution stops at the first successful
dimension and creates no list of all integers up to the cap.
-/

namespace XG.Cyclic.Code.Enum

/-- Try dimensions i+1 through i+n. -/
def scan (r : Raw) : ℕ → ℕ → Option Model
  | _, 0 => none
  | i, n+1 =>
    match atSize r (i+1) with
    | some w => some w
    | none => scan r (i+1) n

theorem scan_snoc (r : Raw) (i n : ℕ) :
    scan r i (n+1) = Option.casesOn (scan r i n) (atSize r (i+n+1)) some := by
  induction n generalizing i with
  | zero =>
    conv_lhs => rw [scan]
    conv_rhs => rw [scan]
    cases atSize r (i+1) <;> rfl
  | succ n ih =>
    conv_lhs => rw [scan]
    conv_rhs => rw [scan]
    cases atSize r (i+1) with
    | some => rfl
    | none =>
      rw [show i+(n+1)+1 = i+1+n+1 by omega]
      exact ih (i+1)

theorem scan_sound {r : Raw} {i n : ℕ} {w : Model} (hw : scan r i n = some w) :
    i < w.1 ∧ w.1 ≤ i+n ∧ Positive r w ∧
      ∀ d, i < d → d < w.1 → atSize r d = none := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at hw
    cases he : atSize r (i+1) with
    | some m =>
      rw [he] at hw
      have em : m = w := Option.some.inj hw
      subst m
      obtain ⟨hd,hp⟩ := atSize_sound he
      exact ⟨by omega,by omega,hp,fun _ _ _ => by omega⟩
    | none =>
      rw [he] at hw
      obtain ⟨hl,hu,hp,hmin⟩ := ih hw
      refine ⟨by omega,by omega,hp,?_⟩
      intro d hd hd'
      by_cases h : d = i+1
      · exact h.symm ▸ he
      · exact hmin d (by omega) hd'

theorem scan_complete (r : Raw) (h : OK r) (d : ℕ) (hw : Witness (table r h) (target r) d)
    (i n : ℕ) (hl : i < d) (hu : d ≤ i+n) : (scan r i n).isSome = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [scan]
    cases he : atSize r (i+1) with
    | some => rfl
    | none =>
      have hd : d ≠ i+1 := by
        intro e
        have htest := atSize_complete r h d hw
        rw [e,he] at htest
        contradiction
      exact ih (i+1) (by omega) (by omega)

theorem scan_at_size {r : Raw} {i n : ℕ} {w : Model} (hw : scan r i n = some w) :
    atSize r w.1 = some w := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at hw
    cases he : atSize r (i+1) with
    | some m =>
      rw [he] at hw
      have em : m = w := Option.some.inj hw
      subst m
      rw [(atSize_sound he).1]
      exact he
    | none =>
      rw [he] at hw
      exact ih hw

open Primrec

theorem scanP : Primrec₂ fun r n => scan r 0 n := by
  let step (r : Raw) (v : ℕ × Option Model) : Option Model :=
    Option.casesOn v.2 (atSize r (v.1+1)) some
  have hp : Primrec₂ step := by
    unfold Primrec₂ step
    exact option_casesOn (snd.comp snd) (atSizeP.comp fst (succ.comp (fst.comp snd)))
      (option_some.comp snd).to₂
  refine (nat_rec (const none) hp).of_eq ?_
  intro r n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan_snoc,Nat.zero_add]
    change step r (n,_) = _
    rw [ih]

end XG.Cyclic.Code.Enum


