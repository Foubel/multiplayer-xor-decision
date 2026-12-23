import LiftRunTable
import SizeExtractVisit

/-! Prefix pruning in the product of free groups. For each row the
residual word is the inverse of the current reading times the target.
Every valid suffix must be long enough and have the correct parity
in every row. Each step adds or removes one letter at the front. -/
namespace XG.LiftRun.Guide
open Wire (Word)
open Fox (Letter)

abbrev Profile := List (ℕ × Word)

def push (u : Letter) (w : Word) : Word :=
  List.casesOn w [u] fun v s =>
    if u.1 = v.1 ∧ u.2 = !v.2 then s else u::v::s

theorem push_reduce (u : Letter) (w : Word) :
    push u (FreeGroup.reduce w) = FreeGroup.reduce (u::w) := rfl

def Fits (r : Profile) (d : ℕ) : Prop :=
  ∀ z ∈ r, z.2.length ≤ d ∧ z.2.length % 2 = d % 2

instance (r : Profile) (d : ℕ) : Decidable (Fits r d) := by unfold Fits; infer_instance

variable (a : Raw)

def residual (p : Word) (i : ℕ) : Word :=
  FreeGroup.reduce (FreeGroup.invRev (Wire.read (data a) p i) ++
    Wire.read (data a) (source a) i)

def profile (p : Word) : Profile := (List.range a.1).map fun i => (i,residual a p i)

def follow (r : Profile) (u : Letter) : Profile :=
  r.map fun z => (z.1,push (Wire.ask (data a) z.1 u.1,!u.2) z.2)

theorem follow_profile (p : Word) (u : Letter) :
    follow a (profile a p) u = profile a (p++[u]) := by
  rw [follow,profile,profile,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,residual,Wire.read,List.map_append,FreeGroup.invRev_append,
    List.append_assoc,push_reduce]
  rfl

theorem residual_suffix {p s : Word} (h : Good a (p++s)) (i : ℕ) (hi : i < a.1) :
    residual a p i = FreeGroup.reduce (Wire.read (data a) s i) := by
  have he := FreeGroup.reduce.exact (h.2.1 i hi)
  have he' : FreeGroup.mk (Wire.read (data a) p i) * FreeGroup.mk (Wire.read (data a) s i) =
      FreeGroup.mk (Wire.read (data a) (source a) i) := by
    rw [FreeGroup.mul_mk]
    simpa only [Wire.read,List.map_append] using he
  unfold residual
  apply FreeGroup.reduce.sound
  rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk,← he',inv_mul_cancel_left]

theorem fits {p s : Word} (h : Good a (p++s)) : Fits (profile a p) s.length := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  dsimp only
  rw [residual_suffix a h _ (List.mem_range.mp hi)]
  obtain ⟨n,hn⟩ := (FreeGroup.reduce.red (L := Wire.read (data a) s i)).length
  have he : (Wire.read (data a) s i).length = s.length := List.length_map _
  omega

def finish (v : Word) : Option Word := if Good a v then some v else none

def walk (A : List Letter) : ℕ → Profile → Word → Option Word
  | 0, _, p => finish a p
  | n+1, r, p => A.findSome? fun u =>
    let z := follow a r u
    if Fits z n then walk A n z (p++[u]) else none

theorem walk_eq (A : List Letter) (d : ℕ) (p : Word) :
    walk a A d (profile a p) p =
      Size.Visit.rows (Size.Visit.elems A) d (fun v => finish a (p++v)) := by
  induction d generalizing p with
  | zero => rw [walk,Size.Visit.rows,List.append_nil]
  | succ n ih =>
    rw [walk,Size.Visit.rows,Size.Visit.elems]
    apply Size.Visit.find_congr
    intro u _
    rw [follow_profile]
    dsimp only
    split
    · rw [ih]
      simp only [List.append_assoc,List.singleton_append]
    · rename_i hn
      symm
      rw [Size.Visit.rows_eq A _ (Size.Visit.elems A) (fun _ => rfl)]
      apply List.findSome?_eq_none_iff.mpr
      intro v hv
      have hl := (Size.Enum.rows_shape hv).1
      rw [finish]
      apply ite_eq_right
      intro hg
      apply hn
      rw [← hl]
      apply fits
      simpa only [List.append_assoc,List.singleton_append] using hg

#print axioms walk_eq
end XG.LiftRun.Guide
