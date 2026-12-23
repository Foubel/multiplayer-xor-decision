import TapeTranslation

namespace XG.Tape
open Turing PartrecToTM2 StateTransition

abbrev Stacks := TM2.Cfg (fun _ : K' => Γ') Λ' (Option Γ')
abbrev TapeCfg := TM1.Cfg Symbol (TM2to1.Λ' K' (fun _ => Γ') Λ' (Option Γ')) (Option Γ')

theorem same_tracks {c c' : Stacks} {d d' : TapeCfg} (h : TM2to1.TrCfg c d)
    (h' : TM2to1.TrCfg c' d') (hs : c.stk = c'.stk) : d.Tape = d'.Tape := by
  cases h with | mk L h =>
  cases h' with | mk R h' =>
  have e : L = R := by
    apply unique_tracks
    intro k
    simp only at hs
    rw [h k,h' k,hs]
  rw [e]

theorem one_tape (c : ToPartrec.Code) (x y : ℕ) (h : c.eval [x] = Part.some [y]) :
    letI := start c
    ListBlank.mk (word y) ∈ TM1.eval (TM2to1.tr stmt) (word x) := by
  let i := start c
  have he := stack_result c x y h
  have hi (n : ℕ) : TM2to1.TrCfg (TM2.init K'.main (Γ := fun _ => Γ')
      (Λ := Λ') (σ := Option Γ') (trList [n])) (TM1.init (word n)) :=
    TM2to1.trCfg_init _ _
  obtain ⟨d,hd,hd'⟩ := StateTransition.tr_eval (TM2to1.tr_respects stmt) (hi x) he
  refine (Part.mem_map_iff _).2 ⟨d,hd',?_⟩
  have hs : (halt [y] : Stacks).stk = (TM2.init K'.main (Γ := fun _ => Γ')
      (Λ := Λ') (σ := Option Γ') (trList [y])).stk := by
    funext k
    cases k <;> rfl
  change d.Tape.right₀ = _
  rw [same_tracks hd (hi y) hs]
  simp only [TM1.init,Turing.Tape.mk₁,Turing.Tape.mk₂,Turing.Tape.mk'_right₀]

theorem simulate {f : ℕ → ℕ} (hf : Computable f) : TapeFunction f := by
  obtain ⟨c,hc⟩ := code_exists hf
  let i := start c
  have h₂ : TM2.Supports stmt (codeSupp c .halt) := tr_supports c .halt
  have h₀ := TM1to0.tr_supports _ (TM2to1.tr_supports _ h₂)
  refine ⟨_,inferInstance,inside _ _ h₀,narrow _ _ h₀,?_⟩
  intro n
  apply Part.eq_some_iff.mpr
  apply restrict_eval _ _ h₀
  rw [TM1to0.tr_eval]
  exact one_tape c n (f n) (hc n)

#print axioms simulate
end XG.Tape
