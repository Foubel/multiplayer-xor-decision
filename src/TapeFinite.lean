import Mathlib.Computability.TuringMachine.ToPartrec

/-! Finitely supported Turing machines can be replaced by machines
whose state type itself is finite. Each transition still reads and
changes only a single tape symbol or moves the head by one position. -/
namespace XG.Tape
open Turing StateTransition

section
variable {Γ Q : Type} [Inhabited Γ] [Inhabited Q]
    (M : TM0.Machine Γ Q) (S : Finset Q)

@[instance_reducible] def inside (hs : TM0.Supports M S) : Inhabited (↥S) := ⟨⟨default,hs.1⟩⟩

def narrow (hs : TM0.Supports M S) : @TM0.Machine Γ (↥S) (inside M S hs) :=
  fun q a => match h : M q.1 a with
    | none => none
    | some (r,act) => some (⟨r, hs.2 h q.2⟩,act)

def shadows (c : TM0.Cfg Γ Q) (d : TM0.Cfg Γ (↥S)) : Prop :=
  c.q = d.q.1 ∧ c.Tape = d.Tape

theorem narrow_respects (hs : TM0.Supports M S) :
    letI := inside M S hs
    Respects (TM0.step M) (TM0.step (narrow M S hs)) (shadows S) := by
  let _i := inside M S hs
  rintro ⟨q,T⟩ ⟨s,U⟩ ⟨h₁,h₂⟩
  change q = s.1 at h₁
  change T = U at h₂
  subst q U
  cases h : M s.1 T.1 with
  | none =>
    simp [TM0.step,h,narrow]
    split <;> simp_all
  | some p =>
    rcases p with ⟨r,b⟩
    simp only [TM0.step,h,Option.map_some]
    refine ⟨⟨⟨r,hs.2 h s.2⟩,_⟩,⟨rfl,rfl⟩,Relation.TransGen.single ?_⟩
    simp only [Option.mem_def,TM0.step,narrow]
    split <;> rename_i hh
    · simp [h] at hh
    · simp [h] at hh
      obtain ⟨rfl,rfl⟩ := hh
      rfl

theorem restrict_eval (hs : TM0.Supports M S) (l : List Γ) (y : ListBlank Γ)
    (hy : y ∈ TM0.eval M l) :
    letI := inside M S hs
    y ∈ TM0.eval (narrow M S hs) l := by
  let _i := inside M S hs
  obtain ⟨c,hc,rfl⟩ := (Part.mem_map_iff _).1 hy
  have he : shadows S (TM0.init l) (TM0.init l) := ⟨rfl,rfl⟩
  obtain ⟨d,hd,hd'⟩ := StateTransition.tr_eval (narrow_respects M S hs) he hc
  exact (Part.mem_map_iff _).2 ⟨d,hd',congrArg Turing.Tape.right₀ hd.2.symm⟩
end

end XG.Tape
