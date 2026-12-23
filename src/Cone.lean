import ConeObstruction
import ConeDepth
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-! Du critère d'annulation abélien (C1) au remplissage (C2) à perte explicite.
Nielsen–Schreier fournit la liberté des sous-groupes de chaque étage. -/
namespace XG.SimpOps
noncomputable section

variable {B : ℕ → Type} [∀ n, Group (B n)] (F : SimpOps B) [∀ n, IsFreeGroup (B n)]

def incl {b h : ℕ} (bh : h ≤ b) : FaceMap (F.deltaOps b) (F.deltaOps h) where
  map _ := Subgroup.inclusion (delta_anti bh)
  face _ _ _ _ := rfl

/-- Une couche stricte jusqu'au degré n permet l'annulation en dimension n+1. -/
theorem kill_of_strict (kill : F.C1) (n h : ℕ) (hh : 2 ≤ h)
    (strict : Strict (F.incl (coneP_ge (n+1) h)) n) :
    ((F.deltaOps (coneQ (n+1) h)).faces n).Kills
      ((F.deltaOps h).d (n+1)) ((F.incl (coneQ_ge (n+1) h)).map (n+1)) := by
  intro x hx
  let f := F.incl (coneP_ge (n+1) h)
  let y : delta (B (n+1)) (coneP (n+1) h) :=
    ⟨x.1, delta_anti (coneA_ge (n+1) (coneP (n+1) h)) x.2⟩
  have cy (i) (hi : i ≤ n+1) : (F.deltaOps (coneP (n+1) h)).d n i y = 1 :=
    Subtype.ext (congrArg (fun z : delta (B n) (coneQ (n+1) h) => z.1) (hx i hi))
  exact obstruction f strict (kill n _ (Nat.le_trans hh (coneP_ge (n+1) h))) y x.2 cy

theorem extend_of_strict (kill : F.C1) (n h : ℕ) (hh : 2 ≤ h)
    (strict : Strict (F.incl (coneP_ge (n+1) h)) n) :
    ((F.deltaOps (coneQ (n+1) h)).faces n).Extends
      ((F.deltaOps h).d (n+1)) ((F.incl (coneQ_ge (n+1) h)).map (n+1)) :=
  (Depth.Faces.kills_iff_extends _ _ ((F.incl (coneQ_ge (n+1) h)).map (n+2)) _
    ((F.incl (coneQ_ge (n+1) h)).face _)).mp (F.kill_of_strict kill n h hh strict)

/-- Construction des couches strictes, par récurrence sur la dimension. -/
theorem strict (kill : F.C1) (n h : ℕ) (hh : 2 ≤ h) :
    Strict (F.incl (coneP_ge (n+1) h)) n := by
  induction n generalizing h with
  | zero => exact strict_zero _
  | succ n ih =>
    exact strict_next (F.incl (coneP_ge (n+1) (coneQ (n+1) h)))
      (F.incl (coneQ_ge (n+1) h)) _ (fun _ => rfl)
      (F.extend_of_strict kill n h hh (ih h hh))
      (ih _ (Nat.le_trans hh (coneQ_ge (n+1) h)))

/-- (C2) en dimension n+1, avec les égalités dans les groupes ambiants. -/
theorem C2 (kill : F.C1) (n h : ℕ) (hh : 2 ≤ h)
    (x : B (n+1)) (hx : x ∈ delta (B (n+1)) (coneQ (n+1) h))
    (cy : ∀ i, i ≤ n+1 → F.d n i x = 1) :
    ∃ u : B (n+2), u ∈ delta (B (n+2)) h ∧
      (∀ i, i ≤ n+1 → F.d (n+1) i u = 1) ∧ F.d (n+1) (n+2) u = x := by
  obtain ⟨u, hu, last⟩ := F.kill_of_strict kill n h hh (F.strict kill n h hh)
    ⟨x, hx⟩ (fun i hi => Subtype.ext (cy i hi))
  exact ⟨u.1, u.2, fun i hi => congrArg Subtype.val (hu i hi), congrArg Subtype.val last⟩

/-- Tout bord compatible à profondeur suffisante a un remplissage exact à h. -/
theorem fill (kill : F.C1) (n h : ℕ) (hh : 2 ≤ h)
    (a : ℕ → B (n+1)) (ha : ∀ i, i ≤ n+2 → a i ∈ delta (B (n+1)) (coneQ (n+1) h))
    (compat : ∀ i j, i ≤ j → j ≤ n+1 → F.d n i (a (j+1)) = F.d n j (a i)) :
    ∃ u : B (n+2), u ∈ delta (B (n+2)) h ∧ ∀ i, i ≤ n+2 → F.d (n+1) i u = a i := by
  let v (i : ℕ) : delta (B (n+1)) (coneQ (n+1) h) :=
    if hi : i ≤ n+2 then ⟨a i, ha i hi⟩ else 1
  have eq (i : ℕ) (hi : i ≤ n+2) : (v i).1 = a i := by simp [v, hi]
  have cv : ((F.deltaOps (coneQ (n+1) h)).faces n).Compatible v := by
    intro i j hij hj
    apply Subtype.ext
    change F.d n i (v (j+1)).1 = F.d n j (v i).1
    rw [eq (j+1) (by omega), eq i (by omega), compat i j hij hj]
  obtain ⟨u, hu⟩ := F.extend_of_strict kill n h hh (F.strict kill n h hh) v cv
  refine ⟨u.1, u.2, ?_⟩
  intro i hi
  exact (congrArg Subtype.val (hu i hi)).trans (eq i hi)

#print axioms XG.SimpOps.C2
#print axioms XG.SimpOps.fill
end
end XG.SimpOps
