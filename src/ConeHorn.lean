import ConeDef
import Moore
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-! Cornes et cônes multiplicatifs. Une couche de cône suffit pour construire
la suivante. Les seules identités imposées aux morphismes sont celles des faces. -/
namespace XG

/-- Prolonger librement les valeurs choisies pour résoudre une famille d'équations
de faces. Les seconds membres doivent être des morphismes. -/
theorem liftFaces {I A X Y : Type} [Group A] [IsFreeGroup A] [Group X] [Group Y]
    (d : I → X →* Y) (v : I → A →* Y) (ok : I → Prop)
    (fill : ∀ a : A, ∃ x : X, ∀ i, ok i → d i x = v i a) :
    ∃ T : A →* X, ∀ i, ok i → ∀ a, d i (T a) = v i a := by
  let f (z : IsFreeGroup.Generators A) := (fill (IsFreeGroup.of z)).choose
  refine ⟨IsFreeGroup.lift f, ?_⟩
  intro i hi
  have h : (d i).comp (IsFreeGroup.lift f) = v i := by
    apply IsFreeGroup.ext_hom
    intro z
    rw [MonoidHom.comp_apply, IsFreeGroup.lift_of]
    exact (fill _).choose_spec i hi
  exact DFunLike.congr_fun h

namespace SimpOps
variable {A B C : ℕ → Type} [∀ n, Group (A n)] [∀ n, Group (B n)] [∀ n, Group (C n)]
variable (F : SimpOps A) (G : SimpOps B) (H : SimpOps C)

/-- Les faces en trois degrés consécutifs du prototype `Moore`. -/
def faces (n : ℕ) : Depth.Faces (n+1) (A (n+2)) (A (n+1)) (A n) where
  d := F.d (n+1)
  e := F.d n
  s := F.s (n+1)
  lowerS := F.s n
  dd := F.dd n
  ds := F.lt n
  dsEq := F.id0 (n+1)

/-- Remplissage d'une corne sans prescription pour la dernière face. -/
theorem horn (n : ℕ) (a : ℕ → A (n+1))
    (ha : ∀ i j, i ≤ j → j ≤ n → F.d n i (a (j+1)) = F.d n j (a i)) :
    ∃ u : A (n+2), ∀ i, i ≤ n+1 → F.d (n+1) i u = a i := by
  suffices fill : ∀ m, m ≤ n+2 → ∃ u, ∀ i, i < m → F.d (n+1) i u = a i by
    obtain ⟨u, hu⟩ := fill _ (Nat.le_refl _)
    exact ⟨u, fun i hi => hu i (Nat.lt_succ_of_le hi)⟩
  intro m hm
  induction m with
  | zero => exact ⟨1, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    have hk : k ≤ n+1 := Nat.le_of_succ_le_succ hm
    obtain ⟨u, hu⟩ := ih (by omega)
    let e := a k * (F.d (n+1) k u)⁻¹
    refine ⟨F.s (n+1) k e * u, ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
    · rw [map_mul, F.id0 _ _ hk]
      exact inv_mul_cancel_right _ _
    · have hzero : F.d n i e = 1 := by
        unfold e
        cases k with
        | zero => exact False.elim (Nat.not_lt_zero _ h)
        | succ j =>
          rw [map_mul, map_inv, ha i j (by omega) (by omega),
              F.dd n i j (by omega) (by omega), hu i h, mul_inv_cancel]
      rw [map_mul, F.lt n i k h hk, hzero, map_one, one_mul, hu i h]

/-- Morphisme compatible aux faces, sans condition sur les dégénérescences. -/
structure FaceMap where
  map : ∀ n, A n →* B n
  face : ∀ n i, i ≤ n+1 → ∀ u, G.d n i (map (n+1) u) = map n (F.d n i u)

/-- Compatibilité de la corne que la couche T prescrira au degré suivant. -/
def Ready (n : ℕ) (T : A n →* B (n+1)) : Prop :=
  ∀ i j, i ≤ j → j ≤ n → ∀ x : A (n+1),
    G.d n i (T (F.d n (j+1) x)) = G.d n j (T (F.d n i x))

variable {F G H} {n : ℕ}

/-- Extension stricte jusqu'au degré indiqué, où l'on ne retient que la dernière
couche et les deux propriétés nécessaires pour poursuivre. -/
def Strict (f : FaceMap F G) (n : ℕ) : Prop :=
  ∃ T : A n →* B (n+1), Ready F G n T ∧ ∀ x, G.d n (n+1) (T x) = f.map n x

theorem strict_zero [IsFreeGroup (A 0)] (f : FaceMap F G) : Strict f 0 := by
  let v : ℕ → A 0 →* B 0 := fun i => if i = 0 then 1 else f.map 0
  have fill : ∀ x, ∃ u, ∀ i, i ≤ 1 → G.d 0 i u = v i x := by
    intro x
    obtain ⟨e, h0, h1⟩ := G.conn (f.map 0 x)
    refine ⟨e, ?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  obtain ⟨T, ht⟩ := liftFaces (G.d 0) v (· ≤ 1) fill
  refine ⟨T, ?_, ht 1 (by decide)⟩
  intro i j hij hj x
  have e : j = 0 := by omega
  have e' : i = 0 := by omega
  subst i j
  rw [ht 0 (by decide), ht 0 (by decide)]
  rfl

theorem ready_next {T : A n →* B (n+1)} {U : A (n+1) →* B (n+2)}
    (step : ∀ i, i ≤ n+1 → ∀ x, G.d (n+1) i (U x) = T (F.d n i x)) :
    Ready F G (n+1) U := by
  intro i j hij hj x
  rw [step i (by omega), step j hj, F.dd _ _ _ hij hj]

theorem next [IsFreeGroup (A (n+1))] {T : A n →* B (n+1)}
    (r : Ready F G n T) :
    ∃ U : A (n+1) →* B (n+2), Ready F G (n+1) U ∧
      ∀ i, i ≤ n+1 → ∀ x, G.d (n+1) i (U x) = T (F.d n i x) := by
  obtain ⟨U,hu⟩ := liftFaces (G.d (n+1)) (fun i => T.comp (F.d n i)) (· ≤ n+1)
    (fun x => G.horn n _ (fun i j hij hj => r i j hij hj x))
  exact ⟨U, ready_next hu, hu⟩

/-- Pour la nouvelle couche stricte on prescrit aussi la dernière face, en
utilisant le remplissage relatif issu de la récurrence en dimension. -/
theorem strict_next [IsFreeGroup (A (n+1))] (f : FaceMap F G) (g : FaceMap G H)
    (k : FaceMap F H) (comp : ∀ x, g.map (n+1) (f.map (n+1) x) = k.map (n+1) x)
    (fill : (G.faces n).Extends (H.d (n+1)) (g.map (n+1)))
    (hf : Strict f n) : Strict k (n+1) := by
  obtain ⟨T, hr, ht⟩ := hf
  let v (i : ℕ) := if i ≤ n+1 then T.comp (F.d n i) else f.map (n+1)
  have vs (i) (hi : i ≤ n+1) (x) : v i x = T (F.d n i x) := by
    simp [v, hi]
  have vl (x) : v (n+2) x = f.map (n+1) x := by simp [v]
  have cv (x : A (n+1)) : (G.faces n).Compatible (fun i => v i x) := by
    intro i j hij hj
    change G.d n i (v (j+1) x) = G.d n j (v i x)
    rw [vs i (by omega)]
    rcases Nat.eq_or_lt_of_le hj with rfl | h
    · rw [vl, ht, f.face _ _ (by omega)]
    · rw [vs (j+1) (by omega)]
      exact hr i j hij (by omega) x
  obtain ⟨U, hu⟩ := liftFaces (H.d (n+1)) (fun i => (g.map (n+1)).comp (v i))
    (· ≤ n+2) (fun x => fill _ (cv x))
  refine ⟨U, ready_next (T := (g.map (n+1)).comp T) ?_, ?_⟩
  · intro i hi x
    rw [hu i (by omega), MonoidHom.comp_apply, vs _ hi, MonoidHom.comp_apply]
  · intro x
    rw [hu _ (by omega), MonoidHom.comp_apply, vl, comp]

end SimpOps
end XG
