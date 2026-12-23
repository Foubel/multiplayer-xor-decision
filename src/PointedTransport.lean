import PointedDef

/-!
Le changement d'alphabet commute aux lectures, à l'aller comme au
retour. Au retour, chaque exposant conservé se lit à sa coordonnée
d'origine dans le mot numéroté.
-/

namespace XG.Pointed
noncomputable section

variable {k m n : ℕ} {E : Type} {B : Fin k → Type}

def encode (a : Option E ≃ Fin m) : FreeGroup E →* FreeGroup (Fin m) :=
  FreeGroup.lift fun e => FreeGroup.of (a (some e)) * (FreeGroup.of (a none))⁻¹

def erase (a : Option E ≃ Fin m) : FreeGroup (Fin m) →* FreeGroup E :=
  FreeGroup.lift fun e => letter (a.symm e)

@[simp] theorem encode_of (a : Option E ≃ Fin m) (e : E) :
    encode a (FreeGroup.of e) = FreeGroup.of (a (some e)) * (FreeGroup.of (a none))⁻¹ :=
  FreeGroup.lift_apply_of

@[simp] theorem erase_of (a : Option E ≃ Fin m) (e : Option E) :
    erase a (FreeGroup.of (a e)) = letter e := by
  rw [erase, FreeGroup.lift_apply_of, Equiv.symm_apply_apply]

@[simp] theorem erase_encode (a : Option E ≃ Fin m) (w : FreeGroup E) :
    erase a (encode a w) = w := by
  have he : (erase a).comp (encode a) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro e
    simp [letter]
  exact DFunLike.congr_fun he w

theorem erase_count [DecidableEq E] (a : Option E ≃ Fin m)
    (w : FreeGroup (Fin m)) (e : E) :
    (exponents E (erase a w)).toAdd e =
      (exponents (Fin m) w).toAdd (a (some e)) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of c =>
    obtain ⟨c,rfl⟩ := a.surjective c
    cases c <;> simp [letter, exponents]
  | inv_of c ih => simp only [map_inv, toAdd_inv, Pi.neg_apply, ih]
  | mul x y hx hy => simp only [map_mul, toAdd_mul, Pi.add_apply, hx, hy]

/-- Rétraction de la somme des alphabets sur le facteur du joueur i.
Les questions des autres joueurs disparaissent. -/
def project (B : Fin k → Type) (i : Fin k) : FreeGroup (Sigma B) →* FreeGroup (B i) :=
  FreeGroup.lift fun x => if h : x.1 = i then FreeGroup.of (h ▸ x.2) else 1

@[simp] theorem project_of (i : Fin k) (x : B i) :
    project B i (FreeGroup.of ⟨i,x⟩) = FreeGroup.of x := by
  simp [project]

variable (q : Table k E B) (a : Option E ≃ Fin m) (b : Option (Sigma B) ≃ Fin n)

def tagged (i : Fin k) : Option E → Option (Sigma B)
  | none => none
  | some e => (q i e).map (Sigma.mk i)

def numbered : XG.Table k m n := fun i j => b (tagged q i (a.symm j))

@[simp] theorem numbered_apply (i : Fin k) (e : Option E) :
    numbered q a b i (a e) = b (tagged q i e) := by
  rw [numbered, Equiv.symm_apply_apply]

theorem forward (i : Fin k) (w : FreeGroup E) :
    FreeGroup.map (numbered q a b i) (encode a w) =
      encode b (FreeGroup.map (Sigma.mk i) (read q i w)) := by
  have e : (FreeGroup.map (numbered q a b i)).comp (encode a) =
      (encode b).comp ((FreeGroup.map (Sigma.mk i)).comp (read q i)) := by
    apply FreeGroup.ext_hom
    intro c
    cases h : q i c <;> simp [tagged, h, letter]
  exact DFunLike.congr_fun e w

theorem backward (i : Fin k) (w : FreeGroup (Fin m)) :
    read q i (erase a w) = project B i (erase b (FreeGroup.map (numbered q a b i) w)) := by
  have e : (read q i).comp (erase a) =
      (project B i).comp ((erase b).comp (FreeGroup.map (numbered q a b i))) := by
    apply FreeGroup.ext_hom
    intro j
    obtain ⟨c,rfl⟩ := a.surjective j
    cases c with
    | none => simp [tagged, letter]
    | some c => cases h : q i c <;> simp [tagged, h, letter]
  exact DFunLike.congr_fun e w

theorem encode_deep {s : ℕ} {w : FreeGroup E} (hw : deepWord q s w) :
    XG.deepWord (numbered q a b) s (encode a w) := by
  intro i
  rw [forward]
  exact deep_map _ (deep_map _ (hw i))

theorem erase_exact {w : FreeGroup (Fin m)} (hw : XG.exactWord (numbered q a b) w) :
    exactWord q (erase a w) := by
  intro i
  rw [backward q a b, hw i, map_one, map_one]

end
end XG.Pointed

