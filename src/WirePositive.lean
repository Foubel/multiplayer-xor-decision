import WirePoint

/-! Positive certificates on raw input. The auxiliary table of signs
has finite support and is allowed to be undefined off the orbit. -/
namespace XG.Wire
variable (r : Raw) {d : ℕ}

def update (s : Moves) (e : ℕ) (v : Vec) : Vec :=
  (List.range r.1).map fun i => sw s i (ask r i e) (v.getD i 0)

def MovesOK (d : ℕ) (s : Moves) : Prop :=
  ∀ i < r.1, ∀ x < r.2.2.1, ∀ a < d, sw s i x a < d ∧ sw s i x (sw s i x a) = a

def Painted (d : ℕ) (s : Moves) (c : Paint) : Prop :=
  (∃ v ∈ tuples d r.1, ink c v ≠ none) ∧
  ∀ e < r.2.1, ∀ v ∈ tuples d r.1,
    ink c (update r s e v) = (ink c v).map (fun b => sign r e ^^ b)

def Positive (w : Model) : Prop :=
  0 < w.1 ∧ MovesOK r w.1 w.2.1 ∧ Painted r w.1 w.2.1 w.2.2

instance (w : Model) : Decidable (Positive r w) := by
  unfold Positive MovesOK Painted; infer_instance

abbrev ActsLike (s : Moves) (f : Switch r.1 r.2.2.1 d) : Prop :=
  ∀ (i : Fin r.1) (x : Fin r.2.2.1) (a : Fin d), sw s i x a = (f i x a).val

variable {s : Moves} {c : Paint} {f : Switch r.1 r.2.2.1 d} {g : Mark r.1 d}

theorem update_vec (h : OK r) (hs : ActsLike r s f) (e : Fin r.2.1) (x : Fin r.1 → Fin d) :
    update r s e (vec x) = vec (fun i => f i (table r h i e) (x i)) := by
  rw [update,range_map,vec,vec]
  apply congrArg List.ofFn
  funext i
  rw [get_ofFn]
  exact hs i (table r h i e) (x i)

theorem flip (a : Option (ZMod 2)) (b : ZMod 2) :
    (a.map (fun x => b+x)).map bit = (a.map bit).map (fun x => bit b ^^ x) := by
  cases a <;> simp [bit_add]

theorem painted_iff (h : OK r) (hs : ActsLike r s f)
    (hc : ∀ x, ink c (vec x) = (g x).map bit) :
    Painted r d s c ↔ Marked (table r h) (target r) f g := by
  constructor
  · rintro ⟨⟨v,hv,hn⟩,he⟩
    obtain ⟨x,rfl⟩ := in_vec hv
    refine ⟨⟨x,?_⟩,?_⟩
    · simpa [hc] using hn
    · intro e y
      have hh := he e e.isLt _ (vec_in y)
      rw [update_vec r h hs e,hc,hc] at hh
      apply ink_inj
      rw [flip,sign_target,hh]
  · rintro ⟨⟨x,hx⟩,he⟩
    refine ⟨⟨_,vec_in x,by simpa [hc] using hx⟩,?_⟩
    intro e he' v hv
    obtain ⟨y,rfl⟩ := in_vec hv
    let a : Fin r.2.1 := ⟨e,he'⟩
    rw [update_vec r h hs a,hc,hc,he,flip,sign_target]

theorem positive_exists (h : OK r) :
    (∃ w, Positive r w) ↔ ∃ d, Witness (table r h) (target r) d := by
  constructor
  · rintro ⟨⟨d,s,c⟩,hd,hs,hc⟩
    change MovesOK r d s at hs
    let f : Switch r.1 r.2.2.1 d :=
      fun i x a => ⟨sw s i x a,(hs _ i.isLt _ x.isLt _ a.isLt).1⟩
    refine ⟨d,hd,f,?_,inkAt c,?_⟩
    · intro i x a
      exact Fin.ext ((hs _ i.isLt _ x.isLt _ a.isLt).2)
    · exact (painted_iff r h (s := s) (f := f) (c := c) (g := inkAt c) (fun _ _ _ => rfl)
        (fun x => (ink_recover c x).symm)).mp hc
  · rintro ⟨d,hd,f,hf,g,hg⟩
    refine ⟨(d,display f,view hd g),hd,?_,(painted_iff r h (sw_display f) (ink_view hd g)).mpr hg⟩
    intro i hi x hx a ha
    let i' : Fin r.1 := ⟨i,hi⟩
    let x' : Fin r.2.2.1 := ⟨x,hx⟩
    let a' : Fin d := ⟨a,ha⟩
    change sw (display f) i' x' a' < d ∧ sw (display f) i' x' (sw (display f) i' x' a') = a'
    rw [sw_display,sw_display,hf i' x' a']
    exact ⟨(f i' x' a').isLt,rfl⟩

end XG.Wire
