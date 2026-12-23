import MagRQuotient

/-!
Le décalage sur le deuxième indice remplace la lettre p par le produit
de sa suivante et d'elle-même. Sur l'algèbre de groupe, la différence
avec l'identité gagne le poids de la lettre éliminée.
-/
namespace XG.MW.Reflection
noncomputable section
open XG.Aug

variable {X : Type} (w : X → ℕ) (a : X)

def up (p : Y a) : Y a := (p.1, p.2+1)

theorem up_weight (p : Y a) : next w a (up a p) = w a + next w a p := by
  simp only [next, up, Nat.succ_mul]
  omega

def shift : FreeGroup (Y a) →* FreeGroup (Y a) :=
  FreeGroup.lift fun p => FreeGroup.of (up a p) * FreeGroup.of p

theorem shift_of (p : Y a) :
    shift a (FreeGroup.of p) = FreeGroup.of (up a p) * FreeGroup.of p :=
  FreeGroup.lift_apply_of

theorem shift_letter (p : Y a) :
    W (next w a) (w a + next w a p)
      (atom (shift a (FreeGroup.of p)) - atom (FreeGroup.of p)) := by
  rw [shift_of, atom_mul, ← up_weight]
  have h := right (W.letter (w := next w a) (up a p)) (atom (FreeGroup.of p))
  rwa [Aug.diff_eq, sub_mul, one_mul] at h

theorem shift_word (g : FreeGroup (Y a)) :
    W (next w a) (w a) (atom (shift a g) - atom g) := by
  induction g using FreeGroup.induction_on with
  | one => rw [map_one, sub_self]; exact W.zero _
  | of p => exact W.lower (Nat.le_add_right _ _) (shift_letter w a p)
  | inv_of p ih =>
    let g := FreeGroup.of p
    have e : atom (shift a g⁻¹) - atom g⁻¹ =
        atom (shift a g)⁻¹ * (atom g - atom (shift a g)) * atom g⁻¹ := by
      rw [map_inv, mul_sub, sub_mul]
      simp only [← atom_mul, mul_inv_cancel_right, inv_mul_cancel, one_mul]
    rw [e, ← neg_sub (atom (shift a g)) (atom g)]
    exact right (left _ (neg ih)) _
  | mul g h hg hh =>
    rw [map_mul, atom_mul, atom_mul]
    have e := W.add (right hg (atom (shift a h))) (left (atom g) hh)
    rwa [sub_mul, mul_sub, sub_add_sub_cancel] at e

theorem shift_base (z : ZR (FreeGroup (Y a))) :
    W (next w a) (w a) (rmap (shift a) z - z) := by
  induction z using atom_induction with
  | zero => rw [map_zero, sub_self]; exact W.zero _
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]
    exact W.add hx hy
  | smul c x hx =>
    rw [map_smul, ← smul_sub]
    exact W.smul c hx
  | basis g =>
    rw [rmap_atom]
    exact shift_word w a g

theorem keep_of_gain {d i : ℕ} {u v : ZR (FreeGroup (Y a))}
    (h : W (next w a) i u) (e : W (next w a) (d+i) (v-u)) :
    W (next w a) i v := by
  simpa only [sub_add_cancel] using W.add (W.lower (Nat.le_add_left _ _) e) h

theorem shift_gain {i : ℕ} {z : ZR (FreeGroup (Y a))} (hz : W (next w a) i z) :
    W (next w a) (w a+i) (rmap (shift a) z - z) := by
  induction hz with
  | base z => exact shift_base w a z
  | letter p =>
    rw [rmap_diff, Aug.diff_eq, Aug.diff_eq, sub_sub_sub_cancel_right]
    exact shift_letter w a p
  | zero i => rw [map_zero, sub_self]; exact W.zero _
  | add _ _ hx hy =>
    rw [map_add, add_sub_add_comm]
    exact W.add hx hy
  | smul c _ hx =>
    rw [map_smul, ← smul_sub]
    exact W.smul c hx
  | @mul i j x y hx hy ex ey =>
    rw [map_mul]
    have p := W.mul ex (keep_of_gain w a hy ey)
    have q := W.mul hx ey
    rw [Nat.add_assoc] at p
    rw [Nat.add_left_comm i] at q
    suffices h : W (next w a) (w a+(i+j))
        ((rmap (shift a) x - x) * rmap (shift a) y + x * (rmap (shift a) y - y)) by
      rwa [sub_mul, mul_sub, sub_add_sub_cancel] at h
    exact W.add p q
  | lower h _ e => exact W.lower (Nat.add_le_add_left h _) e

variable (N : ℕ)

def shiftQ : Module.End ℤ (Q (next w a) N) :=
  (part (next w a) N).mapQ (part (next w a) N) (rmap (shift a)).toLinearMap
    (fun _ hz => keep_of_gain w a hz (shift_gain w a hz))

theorem shiftQ_tr (z : ZR (FreeGroup (Y a))) :
    shiftQ w a N (tr (next w a) N z) = tr (next w a) N (rmap (shift a) z) := rfl

theorem shiftQ_raises : Raises (w a) (shiftQ w a N) := by
  rintro i _ ⟨z, hz, rfl⟩
  rw [shiftQ_tr, ← map_sub]
  exact ⟨_, shift_gain w a hz, rfl⟩

def shiftAuto (ha : 0 < w a) : Q (next w a) N ≃ₗ[ℤ] Q (next w a) N :=
  LinearEquiv.ofBijective (shiftQ w a N) ((shiftQ_raises w a N).bijective ha)

theorem shiftAuto_tr (ha : 0 < w a) (z : ZR (FreeGroup (Y a))) :
    shiftAuto w a N ha (tr (next w a) N z) = tr (next w a) N (rmap (shift a) z) := rfl

end
end XG.MW.Reflection
