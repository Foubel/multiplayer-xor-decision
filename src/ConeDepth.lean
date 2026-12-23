import ConeDef
import DepthAPI
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-! Les profondeurs forment une tour de groupes simpliciaux connexes. -/
namespace XG
noncomputable section

/-- Restriction d'un morphisme à la profondeur courante. -/
def coneRes {G H : Type} [Group G] [Group H] (h : ℕ) (f : G →* H) :
    delta G h →* delta H h :=
  (f.comp (delta G h).subtype).codRestrict (delta H h) (fun x => delta_map f x.2)

namespace SimpOps
variable {B : ℕ → Type} [∀ n, Group (B n)] (F : SimpOps B) [IsFreeGroup (B 0)]

theorem edgeHom : ∃ T : B 0 →* B 1, (∀ x, F.d 0 0 (T x) = 1) ∧
    ∀ x, F.d 0 1 (T x) = x := by
  let v (z : IsFreeGroup.Generators (B 0)) := (F.conn (IsFreeGroup.of z)).choose
  let T : B 0 →* B 1 := IsFreeGroup.lift v
  have eq₀ : (F.d 0 0).comp T = 1 := by
    apply IsFreeGroup.ext_hom
    intro z
    unfold T
    rw [MonoidHom.comp_apply, IsFreeGroup.lift_of]
    exact (F.conn _).choose_spec.1
  have eq₁ : (F.d 0 1).comp T = MonoidHom.id _ := by
    apply IsFreeGroup.ext_hom
    intro z
    unfold T
    rw [MonoidHom.comp_apply, IsFreeGroup.lift_of]
    exact (F.conn _).choose_spec.2
  exact ⟨T, DFunLike.congr_fun eq₀, DFunLike.congr_fun eq₁⟩

def deltaOps (h : ℕ) : SimpOps (fun n => delta (B n) h) where
  d n i := coneRes h (F.d n i)
  s n i := coneRes h (F.s n i)
  id0 n j hj u := Subtype.ext (F.id0 n j hj u.1)
  id1 n j hj u := Subtype.ext (F.id1 n j hj u.1)
  lt n i j hij hj u := Subtype.ext (F.lt n i j hij hj u.1)
  gt n i j hji hi u := Subtype.ext (F.gt n i j hji hi u.1)
  dd n i j hij hj u := Subtype.ext (F.dd n i j hij hj u.1)
  conn v := by
    obtain ⟨T,h₀,h₁⟩ := F.edgeHom
    exact ⟨coneRes h T v, Subtype.ext (h₀ v.1), Subtype.ext (h₁ v.1)⟩

/-- (C1) dans le groupe abélien détecteur. L'indice est décalé de 1. -/
def C1 : Prop :=
  ∀ n h : ℕ, 2 ≤ h → (F.deltaOps h).KillAb n
    (fun x => (x : B (n+1)) ∈ delta (B (n+1)) (coneA (n+1) h))

end SimpOps
end
end XG
