import LiftRunLength

/-! A finite test for the integral augmentation filtration in every
positive degree. Breadth-first traversal of iterated Fox derivatives
keeps the depth as the single recursion parameter. -/
namespace XG.LiftRun
open Wire (Word erase)
namespace Fox
open Aug

def unique (l : List ℕ) : List ℕ :=
  l.foldr (fun i r => if i ∈ r then r else i::r) []

theorem mem_unique {i : ℕ} {l : List ℕ} : i ∈ unique l ↔ i ∈ l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change i ∈ (if j ∈ unique l then unique l else j :: unique l) ↔ _
    by_cases h : j ∈ unique l
    · rw [ite_eq_left h,List.mem_cons,← ih]
      exact ⟨Or.inr,fun z => z.elim (fun e => e.symm ▸ h) id⟩
    · rw [ite_eq_right h,List.mem_cons,List.mem_cons,ih]

def next (Q : List Poly) : List Poly :=
  Q.flatMap fun p => (unique (letters p)).map (derive p)

def OK (Q : List Poly) : Prop := ∀ p ∈ Q, balanced p = true

instance (Q : List Poly) : Decidable (OK Q) := by unfold OK; infer_instance

/-- Test before expanding and omit derivatives at the final level. -/
def check (Q : List Poly) : ℕ → Bool
  | 0 => true
  | t+1 => if OK Q then if t = 0 then true else check (next Q) t else false

/-- A fixed-length recursion, used only to prove primitive recursiveness. -/
abbrev State := List Poly × Bool

def step (s : State) : State :=
  if s.2 = true ∧ OK s.1 then (next s.1,true) else ([],false)

def rounds (s : State) : ℕ → State := Nat.rec s fun _ z => step z

theorem rounds_succ (s : State) (t : ℕ) : rounds s (t+1) = rounds (step s) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg step ih

noncomputable section

theorem next_iff (Q : List Poly) (t : ℕ) :
    (∀ y ∈ next Q, value y ∈ fil F t) ↔
      ∀ p ∈ Q, ∀ i, fox basis (value p) i ∈ fil F t := by
  constructor
  · intro h p hp i
    rw [← value_derive]
    by_cases hi : i ∈ letters p
    · exact h _ (List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨i,mem_unique.mpr hi,rfl⟩⟩)
    · rw [derive_absent hi,value_nil]
      exact Submodule.zero_mem _
  · intro h y hy
    obtain ⟨p,hp,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    rw [value_derive]
    exact h p hp i

theorem layer (Q : List Poly) (t : ℕ) :
    (∀ p ∈ Q, value p ∈ fil F (t+1)) ↔ OK Q ∧ ∀ y ∈ next Q, value y ∈ fil F t := by
  rw [next_iff]
  constructor
  · intro h
    exact ⟨fun p hp => (balanced_iff p).mpr ((fox_fil_iff basis t _).mp (h p hp)).1,
      fun p hp => ((fox_fil_iff basis t _).mp (h p hp)).2⟩
  · rintro ⟨ha,hb⟩ p hp
    exact (fox_fil_iff basis t _).mpr ⟨(balanced_iff p).mp (ha p hp),hb p hp⟩

theorem check_iff (Q : List Poly) (t : ℕ) :
    check Q t = true ↔ ∀ p ∈ Q, value p ∈ fil F t := by
  induction t generalizing Q with
  | zero => exact ⟨fun _ _ _ => Submodule.mem_top,fun _ => rfl⟩
  | succ t ih =>
    rw [check,layer,← ih]
    by_cases h : OK Q
    · rw [ite_eq_left h,and_iff_right h]
      split
      · rename_i e
        subst t
        rfl
      · rfl
    · simp [h]

theorem rounds_iff (s : State) (t : ℕ) :
    (rounds s t).2 = true ↔ s.2 = true ∧ ∀ p ∈ s.1, value p ∈ fil F t := by
  induction t generalizing s with
  | zero =>
    exact ⟨fun h => ⟨h,fun _ _ => Submodule.mem_top⟩,fun h => h.1⟩
  | succ t ih =>
    rw [rounds_succ,ih,layer,← and_assoc,step]
    split
    · rename_i h
      exact ⟨fun x => ⟨h,x.2⟩,fun x => ⟨rfl,x.2⟩⟩
    · rename_i h
      exact ⟨fun x => (Bool.false_ne_true x.1).elim,fun x => (h x.1).elim⟩

end
end Fox

/-- At degree zero this tests membership in the whole group. For positive
degrees it is exactly the test for the power of the augmentation ideal. -/
def depth (t : ℕ) (w : Word) : Bool :=
  let v := FreeGroup.reduce w
  if v = [] then true else if v.length < t then false else Fox.check [Fox.input v] t

theorem depth_delta (t : ℕ) (w : Word) :
    depth t w = true ↔ FreeGroup.mk w ∈ delta (FreeGroup ℕ) t := by
  have he : FreeGroup.mk (FreeGroup.reduce w) = FreeGroup.mk w := by
    rw [← FreeGroup.toWord_mk,FreeGroup.mk_toWord]
  unfold depth
  by_cases hv : FreeGroup.reduce w = []
  · rw [hv,← FreeGroup.one_eq_mk] at he
    rw [← he]
    exact ⟨fun _ => Subgroup.one_mem _,fun _ => ite_eq_left hv⟩
  · by_cases hl : (FreeGroup.reduce w).length < t
    · simp only [ite_eq_right hv,ite_eq_left hl,Bool.false_eq_true,false_iff]
      intro h
      rw [← he] at h
      exact hv (reduced_short (FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem) hl h)
    · simp only [ite_eq_right hv,ite_eq_right hl,Fox.check_iff,List.mem_singleton,
        forall_eq,Fox.value_input,he,mem_delta]

theorem depth_rounds (t : ℕ) (w : Word) :
    (Fox.rounds ([Fox.input w],true) t).2 = depth t w := by
  rw [Bool.eq_iff_iff,depth_delta,Fox.rounds_iff,mem_delta]
  simp only [true_and,List.mem_singleton,forall_eq,Fox.value_input]

theorem depth_short {w : Word} {d : ℕ} (hl : (FreeGroup.reduce w).length < d) :
    depth d w = true ↔ FreeGroup.reduce w = [] := by
  constructor
  · intro hd
    apply reduced_short (FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem) hl
    rw [← FreeGroup.toWord_mk,FreeGroup.mk_toWord]
    exact (depth_delta d w).mp hd
  · intro e
    simp [depth,e]

theorem depth_cap (w : Word) (d b : ℕ) (hl : (FreeGroup.reduce w).length < b) :
    depth (min b d) w = true ↔ depth d w = true := by
  rcases le_total b d with h | h
  · rw [min_eq_left h,depth_short hl,depth_short (hl.trans_le h)]
  · rw [min_eq_right h]

theorem depth_iff {t : ℕ} (ht : 0 < t) (w : Word) :
    depth t w = true ↔ deep t (FreeGroup.mk w) :=
  (depth_delta t w).trans (delta_deep ht)

variable {m : ℕ}

/-- A retraction of the alphabet inclusion exists even for m = 0. -/
theorem erase_delta (t : ℕ) (g : FreeGroup (Fin m)) :
    FreeGroup.map Fin.val g ∈ delta (FreeGroup ℕ) t ↔ g ∈ delta (FreeGroup (Fin m)) t := by
  let f : FreeGroup ℕ →* FreeGroup (Fin m) :=
    FreeGroup.lift fun j => if h : j < m then FreeGroup.of ⟨j,h⟩ else 1
  have he : f.comp (FreeGroup.map Fin.val) = MonoidHom.id (FreeGroup (Fin m)) := by
    apply FreeGroup.ext_hom
    intro i
    simp [f,i.isLt]
  refine ⟨fun h => ?_,delta_map _⟩
  have hh := delta_map f h
  rw [← MonoidHom.comp_apply,he,MonoidHom.id_apply] at hh
  exact hh

abbrev Letters (m : ℕ) := List (Fin m × Bool)

theorem depth_erase {t : ℕ} (ht : 0 < t) (w : Letters m) :
    depth t (w.map erase) = true ↔ deep t (FreeGroup.mk w) := by
  rw [depth_delta,← delta_deep ht,← erase_delta]
  rfl

#print axioms depth_cap
#print axioms depth_iff
#print axioms depth_erase

end XG.LiftRun
