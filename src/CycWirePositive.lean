import CycWireTable

/-! A raw certificate consists of a local dimension, a switch table and
a partial table of residues. Unmarked points have zero amplitude. -/
namespace XG.Cyclic.Code
open Wire (Vec Moves vec vec_in in_vec vec_injective points points_all tuples sw display)

abbrev Paint := List (Vec × Option ℕ)
abbrev Model := ℕ × Moves × Paint

variable {k m n r d : ℕ}

/-- The exact r-fold iteration is evaluated on the untyped table. -/
def turns (s : Moves) (i x b : ℕ) : ℕ → ℕ :=
  Nat.rec b (fun _ v => sw s i x v)

def value (c : Paint) (v : Vec) : Option ℕ := (c.lookup v).getD none

def view (hd : 0 < d) (g : Mark k d r) : Paint :=
  (points k hd).map (fun x => (vec x, (g x).map ZMod.val))

def inkAt (c : Paint) : Mark k d r :=
  fun x => (value c (vec x)).map (fun b => (b : ZMod r))

private theorem lookup_view (l : List (Fin k → Fin d)) (g : Mark k d r) (x : Fin k → Fin d)
    (hx : x ∈ l) :
    List.lookup (vec x) (l.map (fun y => (vec y,(g y).map ZMod.val))) =
      some ((g x).map ZMod.val) := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.map_cons]
    by_cases h : x = y
    · subst y; exact List.lookup_cons_self
    · have h' : (vec x == vec y) = false := by simp [vec_injective.ne h]
      rw [List.lookup_cons,h']
      exact ih ((List.mem_cons.mp hx).resolve_left h)

theorem value_view (hd : 0 < d) (g : Mark k d r) (x : Fin k → Fin d) :
    value (view hd g) (vec x) = (g x).map ZMod.val := by
  rw [value, view, lookup_view _ g x (points_all _ x)]
  rfl

theorem inkAt_view [NeZero r] (hd : 0 < d) (g : Mark k d r) :
    inkAt (view hd g) = g := by
  funext x
  rw [inkAt, value_view]
  cases g x <;> simp

variable (a : Raw)

def ink (c : Paint) (v : Vec) := (value c v).map (fun b => b % modulus a)
def shift (e b : ℕ) := (label a e + b) % modulus a

def MovesOK (d : ℕ) (s : Moves) : Prop :=
  ∀ i < a.1, ∀ x < a.2.2.1, ∀ b < d,
    sw s i x b < d ∧ turns s i x b (modulus a) = b

def Painted (d : ℕ) (s : Moves) (c : Paint) : Prop :=
  (∃ v ∈ tuples d a.1, ink a c v ≠ none) ∧
  ∀ e < a.2.1, ∀ v ∈ tuples d a.1,
    ink a c (Wire.update (base a) s e v) = (ink a c v).map (shift a e)

def Positive (w : Model) : Prop :=
  0 < w.1 ∧ MovesOK a w.1 w.2.1 ∧ Painted a w.1 w.2.1 w.2.2

instance (d : ℕ) (s : Moves) : Decidable (MovesOK a d s) := by
  unfold MovesOK
  infer_instance

instance (d : ℕ) (s : Moves) (c : Paint) : Decidable (Painted a d s c) := by
  unfold Painted
  infer_instance

instance (w : Model) : Decidable (Positive a w) := by
  unfold Positive
  infer_instance

theorem ink_recover (c : Paint) (x : Fin k → Fin d) :
    (inkAt (r := modulus a) c x).map ZMod.val = ink a c (vec x) := by
  unfold inkAt ink
  cases value c (vec x) <;> simp [ZMod.val_natCast]

theorem ink_view (h : OK a) (hd : 0 < d) (g : Mark k d (modulus a)) (x : Fin k → Fin d) :
    ink a (view hd g) (vec x) = (g x).map ZMod.val := by
  let : NeZero (modulus a) := nz a h
  rw [← ink_recover, inkAt_view]

theorem shift_option (h : OK a) (u : Option (ZMod (modulus a))) (e : Fin a.2.1) :
    (u.map (fun b => target a e + b)).map ZMod.val = (u.map ZMod.val).map (shift a e) := by
  let : NeZero (modulus a) := nz a h
  cases u <;> simp only [Option.map_none, Option.map_some, ZMod.val_add, target_val a h, shift]

theorem val_inj [NeZero r] : Function.Injective (Option.map (@ZMod.val r)) := by
  intro x y he
  cases x <;> cases y <;> simp_all [ZMod.val_injective r |>.eq_iff]

variable {s : Moves} {c : Paint} {f : Switch a.1 a.2.2.1 d} {g : Mark a.1 d (modulus a)}

theorem turns_val (hf : Wire.ActsLike (base a) s f) (i : Fin a.1)
    (x : Fin a.2.2.1) (b : Fin d) (u : ℕ) :
    turns s i x b u = ((f i x)^[u] b).val := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change sw s i x (turns s i x b u) = _
    rw [ih, Function.iterate_succ_apply']
    exact hf _ _ _

theorem painted_iff (h : OK a) (hf : Wire.ActsLike (base a) s f)
    (hc : ∀ x, ink a c (vec x) = (g x).map ZMod.val) :
    Painted a d s c ↔ Marked (table a h) (target a) f g := by
  let : NeZero (modulus a) := nz a h
  have move (e : Fin a.2.1) (x : Fin a.1 → Fin d) :
      Wire.update (base a) s e (vec x) = vec (fun i => f i (table a h i e) (x i)) :=
    Wire.update_vec (base a) h.2.1 hf e x
  constructor
  · rintro ⟨⟨v,hv,hn⟩,he⟩
    obtain ⟨x,rfl⟩ := in_vec hv
    refine ⟨⟨x,?_⟩,?_⟩
    · simpa [hc] using hn
    · intro e y
      have hh := he e e.isLt _ (vec_in y)
      rw [move, hc, hc] at hh
      apply val_inj
      rw [shift_option a h, hh]
  · rintro ⟨⟨x,hx⟩,he⟩
    refine ⟨⟨_,vec_in x,by simpa [hc] using hx⟩,?_⟩
    intro e he' v hv
    obtain ⟨y,rfl⟩ := in_vec hv
    let j : Fin a.2.1 := ⟨e,he'⟩
    rw [move j, hc, hc, he, shift_option a h]

def switches (w : Model) (hw : Positive a w) : Switch a.1 a.2.2.1 w.1 :=
  fun i x b => ⟨sw w.2.1 i x b, (hw.2.1 _ i.isLt _ x.isLt _ b.isLt).1⟩

theorem switches_period (w : Model) (hw : Positive a w) :
    Period (modulus a) (switches a w hw) := by
  intro i x b
  apply Fin.ext
  rw [← turns_val a (s := w.2.1) (f := switches a w hw) (fun _ _ _ => rfl)]
  exact (hw.2.1 _ i.isLt _ x.isLt _ b.isLt).2

theorem of_positive (h : OK a) (w : Model) (hw : Positive a w) :
    Witness (table a h) (target a) w.1 :=
  ⟨hw.1, switches a w hw, switches_period a w hw, inkAt w.2.2,
    (painted_iff a h (s := w.2.1) (f := switches a w hw) (c := w.2.2)
      (g := inkAt w.2.2) (fun _ _ _ => rfl) (fun x => (ink_recover a _ x).symm)).mp hw.2.2⟩

theorem display_ok (hf : Period (modulus a) f) : MovesOK a d (display f) := by
  intro i hi x hx b hb
  let i' : Fin a.1 := ⟨i,hi⟩
  let x' : Fin a.2.2.1 := ⟨x,hx⟩
  let b' : Fin d := ⟨b,hb⟩
  have ht := turns_val a (f := f) (Wire.sw_display f) i' x' b' (modulus a)
  rw [hf] at ht
  exact ⟨(Wire.sw_display f i' x' b').trans_lt (f i' x' b').isLt,ht⟩

end XG.Cyclic.Code
