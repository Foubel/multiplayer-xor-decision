import TapeFinite

/-! Translate natural number programs to a single finite-state, one-tape
machine using Mathlib's verified compilation. The same machine must work
on every argument. Results concern termination and the contents of the
tape. They do not assert an efficiency bound for this compiler. -/
namespace XG.Tape
open Turing PartrecToTM2 StateTransition

instance stackFin : Fintype K' :=
  ⟨{.main,.rev,.aux,.stack},fun k => by cases k <;> simp⟩

abbrev Symbol := TM2to1.Γ' K' (fun _ => Γ')

/-- Nonnegative integer on the main track of a one-tape TM. The
separator is first, followed by its binary digits, most significant
first. The remaining tracks start blank. -/
def word (n : ℕ) : List Symbol :=
  TM2to1.trInit (Γ := fun _ => Γ') K'.main (trList [n])

/-- The state type and tape alphabet are finite. The machine is fixed
before the universal quantifier over the input. -/
def TapeFunction (f : ℕ → ℕ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine Symbol Q),
    ∀ x : ℕ, TM0.eval M (word x) = Part.some (ListBlank.mk (word (f x)))

theorem code_exists {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : ToPartrec.Code, ∀ n : ℕ, c.eval [n] = Part.some [f n] := by
  obtain ⟨c,hc⟩ := ToPartrec.Code.exists_code
    ((Nat.Partrec'.part_iff₁ (f := fun x => Part.some (f x))).mpr hf)
  exact ⟨c,fun n => hc ⟨[n],rfl⟩⟩

abbrev stmt (l : Λ') : TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ') := tr l

@[instance_reducible] def start (c : ToPartrec.Code) : Inhabited Λ' :=
  ⟨trNormal c .halt⟩

theorem start_cfg (c : ToPartrec.Code) (n : ℕ) :
    letI := start c
    init c [n] = TM2.init K'.main (Γ := fun _ => Γ') (trList [n]) := by
  let i := start c
  unfold init TM2.init
  congr 1
  funext k
  cases k <;> rfl

theorem stack_result (c : ToPartrec.Code) (x y : ℕ) (h : c.eval [x] = Part.some [y]) :
    letI := start c
    halt [y] ∈ eval (TM2.step stmt)
      (TM2.init K'.main (Γ := fun _ => Γ') (trList [x])) := by
  let i := start c
  rw [← start_cfg]
  apply Part.eq_some_iff.mp
  rw [show TM2.step stmt = TM2.step tr from rfl,PartrecToTM2.tr_eval,h]
  rfl

theorem unique_tracks {L R : ListBlank (K' → Option Γ')}
    (h : ∀ k : K', ListBlank.map (proj k) L = ListBlank.map (proj k) R) :
    L = R := by
  apply ListBlank.ext
  intro i
  funext k
  have he := congrArg (fun l => l.nth i) (h k)
  simp only [ListBlank.nth_map] at he
  exact he

end XG.Tape
