import ConeTableDef

/-! Fonctorialité des tableaux, des groupes par axes et des noyaux profonds. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} {q : Table k m n} {T M P U : Finset (Fin k)} {X Y Z : Type}

theorem Joined.mono {a b} (r : Joined q T a b) (h : T ⊆ M) : Joined q M a b := by
  induction r with
  | refl a => exact .refl a
  | step i hi he => exact .step i (h hi) he
  | symm _ ih => exact .symm ih
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

theorem bar_eq {a b} : bar q M a = bar q M b ↔ Joined q M a b :=
  ⟨Quotient.exact, Quotient.sound (s := join q M) (a := a) (b := b)⟩

variable (q)

def toQ (h : T ⊆ M) : Q q T → Q q M :=
  Quotient.map id (fun {_ _} r => Joined.mono r h)

def toW (h : T ⊆ M) : W q T →* W q M := FreeGroup.map (toQ q h)
def R (i : Fin k) := (FreeGroup.map (q i)).ker
def N (M : Finset (Fin k)) (i : Fin k) := (toW q (Finset.subset_insert i M)).ker

@[simp] theorem toQ_bar (h : T ⊆ M) (a) : toQ q h (bar q T a) = bar q M a := rfl
@[simp] theorem toW_proj (h : T ⊆ M) (x) : toW q h (proj q T x) = proj q M x :=
  FreeGroup.map.comp _ _ _

theorem toQ_comp (h : T ⊆ M) (g : M ⊆ P) (a) :
    toQ q g (toQ q h a) = toQ q (Finset.Subset.trans h g) a :=
  Quotient.inductionOn a (fun _ => rfl)

theorem toW_comp (h : T ⊆ M) (g : M ⊆ P) (x) :
    toW q g (toW q h x) = toW q (Finset.Subset.trans h g) x := by
  unfold toW
  rw [FreeGroup.map.comp, show toQ q g ∘ toQ q h =
    toQ q (Finset.Subset.trans h g) from funext (toQ_comp q h g)]

theorem bar_surj (M : Finset (Fin k)) : Function.Surjective (bar q M) :=
  fun a => Quotient.inductionOn a fun x => ⟨x, rfl⟩

theorem proj_surj (M : Finset (Fin k)) : Function.Surjective (proj q M) :=
  FreeGroup.map_surjective (bar_surj q M)

@[simp] theorem pull_id (x : G q X) : pull q id x = x := FreeGroup.map.id _

theorem pull_comp (f : X → Y) (g : Y → Z) (x : G q Z) :
    pull q f (pull q g x) = pull q (g ∘ f) x := FreeGroup.map.comp _ _ _

@[simp] theorem pull_const (f : X → Y) (x) :
    pull q f (const q Y x) = const q X x := FreeGroup.map.comp _ _ _

@[simp] theorem eval_const (u : Fin k → X) (x) : eval q u (const q X x) = x :=
  (FreeGroup.map.comp _ _ _).trans (FreeGroup.map.id _)

theorem eval_pull (u : Fin k → X) (f : X → Y) (x) :
    eval q u (pull q f x) = eval q (f ∘ u) x := FreeGroup.map.comp _ _ _

theorem pull_at (X : Type) (y : Y) (x) :
    pull q (fun _ : X => y) x = const q X (eval q (fun _ => y) x) := by
  unfold pull const eval
  rw [FreeGroup.map.comp]
  rfl

theorem emb_injective (T : Finset (Fin k)) (X : Type) :
    Function.Injective (emb q T X) := FreeGroup.map_injective Subtype.val_injective

theorem emb_mem (x : FreeGroup (Letters q T X)) : emb q T X x ∈ axis q T X :=
  ⟨x, rfl⟩

theorem const_axis (T : Finset (Fin k)) (X : Type) (x) : const q X x ∈ axis q T X :=
  ⟨FreeGroup.map (fun a => (⟨col q X a, fun _ _ _ => rfl⟩ : Letters q T X)) x,
    FreeGroup.map.comp _ _ _⟩

variable {q}

theorem axis_mono (h : T ⊆ M) : axis q T X ≤ axis q M X := by
  rintro _ ⟨x,rfl⟩
  let f : Letters q T X → Letters q M X :=
    fun a => ⟨a.1, fun u v p => a.2 u v (fun j hj => p j (h hj))⟩
  exact ⟨FreeGroup.map f x, FreeGroup.map.comp _ _ _⟩

def reindex (T : Finset (Fin k)) (f : X → Y) (a : Letters q T Y) : Letters q T X :=
  ⟨a.1.reindex f, fun _ _ p => a.2 _ _ (fun j hj => congrArg f (p j hj))⟩

theorem pull_emb (f : X → Y) (w : FreeGroup (Letters q T Y)) :
    pull q f (emb q T Y w) = emb q T X (FreeGroup.map (reindex T f) w) := by
  unfold pull emb
  rw [FreeGroup.map.comp, FreeGroup.map.comp]
  rfl

theorem pull_axis (f : X → Y) {y : G q Y} (h : y ∈ axis q T Y) :
    pull q f y ∈ axis q T X := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨_, (pull_emb f x).symm⟩

theorem eval_axis {x : G q X} (hx : x ∈ axis q T X)
    {u v : Fin k → X} (e : ∀ i ∈ T, u i = v i) : eval q u x = eval q v x := by
  obtain ⟨w,rfl⟩ := hx
  unfold eval emb
  rw [FreeGroup.map.comp, FreeGroup.map.comp]
  exact congrArg (fun f => FreeGroup.map f w) (funext fun a => a.2 u v e)

theorem read_eval {i : Fin k} {u v : Fin k → X}
    (e : ∀ j, j ≠ i → u j = v j) (x : G q X) :
    FreeGroup.map (q i) (eval q u x) = FreeGroup.map (q i) (eval q v x) := by
  unfold eval
  rw [FreeGroup.map.comp, FreeGroup.map.comp]
  exact congrArg (fun f => FreeGroup.map f x) (funext fun a => a.read i u v e)

theorem Cell.joined {a : Cell q X} (ha : a.Uses T) (h : T ⊆ M)
    (u v : Fin k → X) : Joined q M (a.val u) (a.val v) := by
  suffices aux : ∀ S : Finset (Fin k), S ⊆ M → ∀ w : Fin k → X,
      (∀ j ∈ T, j ∉ S → w j = v j) → Joined q M (a.val w) (a.val v) from
    aux T h u (fun _ hj hn => (hn hj).elim)
  intro S hs
  induction S using Finset.induction_on with
  | empty =>
    intro w hw
    rw [ha w v (fun j hj => hw j hj (Finset.notMem_empty _))]
    exact .refl _
  | @insert i S _ ih =>
    intro w hw
    obtain ⟨hi,hs⟩ := Finset.insert_subset_iff.mp hs
    let w' := Function.update w i (v i)
    refine .trans (.step i hi (a.read i w w' ?_)) (ih hs w' ?_)
    · exact fun j hj => (Function.update_of_ne hj _ _).symm
    · intro j hj nj
      by_cases ji : j = i
      · subst j
        exact Function.update_self _ _ _
      · rw [show w' j = w j from Function.update_of_ne ji _ _]
        exact hw j hj (by simpa [ji] using nj)

theorem proj_eval_axis {x : G q X} (hx : x ∈ axis q T X) (h : T ⊆ M)
    (u v : Fin k → X) : proj q M (eval q u x) = proj q M (eval q v x) := by
  obtain ⟨w,rfl⟩ := hx
  unfold proj eval emb
  simp only [FreeGroup.map.comp]
  exact congrArg (fun f => FreeGroup.map f w)
    (funext fun a => bar_eq.mpr (Cell.joined a.2 h u v))

theorem mem_A {x : G q X} : x ∈ A q T M X ↔
    x ∈ axis q T X ∧ ∀ u, proj q M (eval q u x) = 1 := by
  simp only [A, Subgroup.mem_inf, Subgroup.mem_iInf, MonoidHom.mem_ker, MonoidHom.comp_apply]

theorem A_of_eval {x : G q X} (hx : x ∈ axis q T X) (h : T ⊆ M)
    (u : Fin k → X) (he : proj q M (eval q u x) = 1) : x ∈ A q T M X :=
  mem_A.mpr ⟨hx, fun v => (proj_eval_axis hx h v u).trans he⟩

theorem A_axis : A q T M X ≤ axis q T X := fun _ h => (mem_A.mp h).1

theorem A_mono (h : T ⊆ U) (g : M ⊆ P) : A q T M X ≤ A q U P X := by
  intro x hx
  obtain ⟨a,b⟩ := mem_A.mp hx
  refine mem_A.mpr ⟨axis_mono h a, ?_⟩
  intro u
  rw [← toW_proj q g, b, map_one]

theorem K_A (h : T ⊆ M) : K q T X ≤ A q T M X :=
  A_mono (Finset.Subset.refl _) h

theorem pull_A (f : X → Y) {y : G q Y} (h : y ∈ A q T M Y) :
    pull q f y ∈ A q T M X := by
  obtain ⟨a,b⟩ := mem_A.mp h
  refine mem_A.mpr ⟨pull_axis f a, ?_⟩
  intro u
  rw [eval_pull, b]

def pullA (q : Table k m n) (T M : Finset (Fin k)) (f : X → Y) :
    A q T M Y →* A q T M X :=
  ((pull q f).comp (A q T M Y).subtype).codRestrict _ (fun x => pull_A f x.2)

variable {s t : ℕ}

theorem mem_rel {x : G q X} :
    x ∈ rel q T M X t ↔ ∃ hx : x ∈ A q T M X,
      (⟨x,hx⟩ : A q T M X) ∈ delta (A q T M X) t := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.2,hz⟩
  · rintro ⟨hx,hz⟩
    exact ⟨⟨x,hx⟩,hz,rfl⟩

theorem rel_A : rel q T M X t ≤ A q T M X :=
  fun _ h => (mem_rel.mp h).choose

theorem rel_delta : rel q T M X t ≤ delta (G q X) t := by
  rintro _ ⟨z,hz,rfl⟩
  exact delta_map _ hz

theorem rel_mono (h : T ⊆ U) (g : M ⊆ P) (d : s ≤ t) :
    rel q T M X t ≤ rel q U P X s := by
  rintro _ ⟨z,hz,rfl⟩
  let f : A q T M X →* A q U P X := Subgroup.inclusion (A_mono h g)
  exact ⟨f z, delta_map f (delta_anti d hz), rfl⟩

theorem rel_anti (d : s ≤ t) : rel q T M X t ≤ rel q T M X s :=
  rel_mono (Finset.Subset.refl _) (Finset.Subset.refl _) d

theorem rel_one : rel q T M X 1 = A q T M X := by
  refine le_antisymm rel_A ?_
  intro x hx
  refine mem_rel.mpr ⟨hx, ?_⟩
  rw [mem_delta, fil_one]
  exact diff_mem _

theorem pull_rel (f : X → Y) {y : G q Y} (h : y ∈ rel q T M Y t) :
    pull q f y ∈ rel q T M X t := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨pullA q T M f z, delta_map _ hz, rfl⟩

theorem Correction.axes_start {b : ℕ} (C : Correction q M b) [Nonempty X]
    (h : T ⊆ M) {x : G q X} (hx : x ∈ A q T M X) :
    C.C start x ∈ axis q T X := by
  simpa only [Finset.union_empty] using C.axes start x T ∅ h hx (fun _ _ _ => rfl)

theorem Correction.pull_start {b : ℕ} (C : Correction q M b) [Nonempty X] [Nonempty Y]
    (f : X → Y) {x : G q Y} (hx : x ∈ A q M M Y) :
    pull q f (C.C start x) = C.C start (pull q f x) := C.natural _ _ _ hx

end
end XG.Grid
