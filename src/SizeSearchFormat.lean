import SizeSearch

/-!
The output tables have canonical finite shape. In particular, reading
them as typed switches and partial signs and encoding them again returns
the very same lists, with all entries in order and no repeated color key.
-/

namespace XG.Size
open Wire

namespace Enum

theorem rows_length {α : Type} (a : List α) (n : ℕ) :
    (rows a n).length = a.length^n := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    change (a.flatMap (fun x => (rows a n).map (fun v => x::v))).length = _
    simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
      smul_eq_mul, ih, pow_succ']

theorem rows_nodup {α : Type} {a : List α} (ha : a.Nodup) (n : ℕ) :
    (rows a n).Nodup := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    change (a.flatMap (fun x => (rows a n).map (fun v => x::v))).Nodup
    refine List.nodup_flatMap.mpr ⟨?_,ha.pairwise_of_forall_ne ?_⟩
    · intro x _
      exact ih.map (fun _ _ h => (List.cons.inj h).2)
    · intro x _ y _ hxy z hx hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,he⟩ := List.mem_map.mp hy
      exact hxy (List.cons.inj he).1.symm

theorem rows_shape {α : Type} {a : List α} {n : ℕ} {l : List α} (hl : l ∈ rows a n) :
    l.length = n ∧ ∀ x ∈ l, x ∈ a := by
  induction n generalizing l with
  | zero =>
    simp [rows] at hl
    simp [hl]
  | succ n ih =>
    change l ∈ a.flatMap (fun x => (rows a n).map (fun v => x::v)) at hl
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨he,hv'⟩ := ih hv
    exact ⟨by simp [he],fun y hy => (List.mem_cons.mp hy).elim (fun e => e.symm ▸ hx) (hv' y)⟩

theorem rows_as_fn {α : Type} {a : List α} {n : ℕ} {l : List α} (hl : l ∈ rows a n) :
    ∃ f : Fin n → α, List.ofFn f = l ∧ ∀ i, f i ∈ a := by
  obtain ⟨he,h⟩ := rows_shape hl
  subst n
  exact ⟨l.get,List.ofFn_get _,fun i => h _ (List.get_mem _ _)⟩

theorem tuples_length (d k : ℕ) : (tuples d k).length = d^k := by
  change (rows (List.range d) k).length = _
  rw [rows_length,List.length_range]

theorem tuples_nodup (d k : ℕ) : (tuples d k).Nodup :=
  rows_nodup List.nodup_range k

theorem moves_length (r : Raw) (d : ℕ) :
    (moves r d).length = ((d^d)^r.2.2.1)^r.1 := by
  rw [moves,rows_length,rows_length,tuples_length]

theorem moves_nodup (r : Raw) (d : ℕ) : (moves r d).Nodup :=
  rows_nodup (rows_nodup (tuples_nodup _ _) _) _

theorem moves_as_switch (r : Raw) {d : ℕ} {s : Moves} (hs : s ∈ moves r d) :
    ∃ f : Switch r.1 r.2.2.1 d, display f = s := by
  obtain ⟨a,rfl,ha⟩ := rows_as_fn hs
  choose b hb hb' using fun i => rows_as_fn (ha i)
  choose c hc using fun i j => in_vec (hb' i j)
  refine ⟨c,?_⟩
  apply congrArg List.ofFn
  funext i
  rw [← hb i]
  exact congrArg List.ofFn (funext (hc i))

theorem paints_length (vs : List Vec) : (paints vs).length = 3^vs.length := by
  induction vs with
  | nil => simp [paints]
  | cons v vs ih =>
    change (colors.flatMap (fun b => (paints vs).map (fun c => (v,b)::c))).length = _
    simp only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate,
      smul_eq_mul,ih,List.length_cons,pow_succ']
    rfl

theorem paints_keys {vs : List Vec} {c : Paint} (hc : c ∈ paints vs) :
    c.map Prod.fst = vs := by
  induction vs generalizing c with
  | nil =>
    simp [paints] at hc
    simp [hc]
  | cons v vs ih =>
    change c ∈ colors.flatMap (fun b => (paints vs).map (fun p => (v,b)::p)) at hc
    obtain ⟨b,_,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    rw [List.map_cons,ih hp]

theorem paints_nodup (vs : List Vec) : (paints vs).Nodup := by
  induction vs with
  | nil => simp [paints]
  | cons v vs ih =>
    change (colors.flatMap (fun b => (paints vs).map (fun c => (v,b)::c))).Nodup
    have hc : colors.Nodup := by decide
    refine List.nodup_flatMap.mpr ⟨?_,hc.pairwise_of_forall_ne ?_⟩
    · intro b _
      exact ih.map (fun _ _ h => (List.cons.inj h).2)
    · intro b _ b' _ hbb z h h'
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨u',_,he⟩ := List.mem_map.mp h'
      exact hbb (congrArg Prod.snd (List.cons.inj he).1.symm)

theorem recover_keys (c : Paint) (h : (c.map Prod.fst).Nodup) :
    (c.map Prod.fst).map (fun v => (v,ink c v)) = c := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    obtain ⟨v,b⟩ := x
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.map_cons,List.map_cons]
    refine congrArg₂ List.cons ?_ (Eq.trans ?_ (ih h.2))
    · simp [ink,List.lookup_cons_self]
    · apply List.map_congr_left
      intro u hu
      have ne : u ≠ v := by
        intro e
        rw [e] at hu
        exact h.1 hu
      simp only [ink,List.lookup_cons,show (u == v) = false by simp [ne]]

theorem recover_paints {d k : ℕ} (hd : 0 < d) {c : Paint}
    (hc : c ∈ paints (tuples d k)) : view hd (inkAt (k := k) c) = c := by
  have he := paints_keys hc
  refine Eq.trans ?_ (recover_keys c (he.symm ▸ tuples_nodup d k))
  rw [view, points, List.map_map, he]
  apply List.map_congr_left
  intro v hv
  obtain ⟨x,rfl⟩ := in_vec hv
  let y : Fin k → Fin d := fun i =>
    ⟨(vec x).getD i.val 0 % d, Nat.mod_lt _ hd⟩
  have ey : y = x := by
    funext i
    apply Fin.ext
    exact (congrArg (· % d) (get_ofFn (fun j => (x j).val) i 0)).trans
      (Nat.mod_eq_of_lt (x i).isLt)
  change (vec y,(inkAt c y).map bit) = _
  rw [ey,ink_recover]

theorem atSize_tables {r : Raw} {d : ℕ} {w : Model} (hw : atSize r d = some w) :
    w.2.1 ∈ moves r d ∧ w.2.2 ∈ paints (tuples d r.1) := by
  obtain ⟨l,s,m,he,hs,_⟩ := List.findSome?_eq_some_iff.mp hw
  unfold trial at hs
  split at hs
  · obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨he.symm ▸ List.mem_append_right _ List.mem_cons_self, List.mem_of_find?_eq_some hc⟩
  · contradiction

theorem scan_at_size {r : Raw} {i n : ℕ} {w : Model} (hw : scan r i n = some w) :
    atSize r w.1 = some w := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at hw
    cases he : atSize r (i+1) with
    | some m =>
      rw [he] at hw
      have em : m = w := Option.some.inj hw
      subst m
      rw [(atSize_sound he).1]
      exact he
    | none =>
      rw [he] at hw
      exact ih hw

end Enum

theorem produce_tables {r : Raw} {cap : ℕ} {w : Model} (hw : produce r cap = some w) :
    w.2.1 ∈ Enum.moves r w.1 ∧ w.2.2 ∈ Enum.paints (tuples w.1 r.1) := by
  have h := (produce_sound hw).1
  rw [produce,ite_eq_left h] at hw
  exact Enum.atSize_tables (Enum.scan_at_size hw)

theorem produce_canonical {r : Raw} {cap : ℕ} {w : Model} (hw : produce r cap = some w)
    (hp : Positive r w) :
    display (switches r w hp) = w.2.1 ∧
    view hp.1 (inkAt (k := r.1) w.2.2) = w.2.2 := by
  obtain ⟨hs,hc⟩ := produce_tables hw
  refine ⟨?_,Enum.recover_paints hp.1 hc⟩
  obtain ⟨f,he⟩ := Enum.moves_as_switch r hs
  have hf : switches r w hp = f := by
    funext i x a
    apply Fin.ext
    change sw w.2.1 i x a = _
    rw [← he,sw_display]
  rw [hf,he]

/-- Every successful return is the exact list encoding of a typed
certificate in least dimension. -/
theorem produce_typed {r : Raw} {cap : ℕ} {w : Model} (hw : produce r cap = some w) :
    ∃ (h : OK r) (d : ℕ) (hd : 0 < d) (f : Switch r.1 r.2.2.1 d) (g : Mark r.1 d),
      w = (d,display f,view hd g) ∧ d ≤ cap ∧ Invol f ∧ Marked (table r h) (target r) f g ∧
      ∀ e, Witness (table r h) (target r) e → d ≤ e := by
  obtain ⟨h,hu,hp⟩ := produce_sound hw
  obtain ⟨hs,hc⟩ := produce_canonical hw hp
  exact ⟨h,w.1,hp.1,switches r w hp,inkAt w.2.2,by rw [hs,hc],hu,
    switches_invol r w hp,ink_marked r h w hp,fun _ => produce_minimal hw h⟩

end XG.Size

