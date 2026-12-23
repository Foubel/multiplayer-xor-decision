import WireTable

/-! Primitive-recursive enumeration of all coordinate tuples, including
the empty tuple for a game with no players. -/
namespace XG.Wire
variable {k m n d : ℕ}

abbrev Vec := List ℕ
abbrev Paint := List (Vec × Option Bool)
abbrev Moves := List (List (List ℕ))
abbrev Model := ℕ × Moves × Paint

def tuples (d : ℕ) : ℕ → List Vec :=
  Nat.rec [[]] fun _ l => (List.range d).flatMap (fun x => l.map (fun v => x::v))

def vec (x : Fin k → Fin d) : Vec := List.ofFn (fun i => (x i).val)

theorem vec_injective : Function.Injective (vec (k := k) (d := d)) := by
  intro x y he
  have hh := List.ofFn_injective he
  exact funext fun i => Fin.ext (congrFun hh i)

theorem vec_in (x : Fin k → Fin d) : vec x ∈ tuples d k := by
  induction k with
  | zero => simp [vec,tuples]
  | succ k ih =>
    change vec x ∈ (List.range d).flatMap (fun a => (tuples d k).map (fun v => a::v))
    refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (x 0).isLt,?_⟩
    exact List.mem_map.mpr ⟨_,ih (fun i => x i.succ),(List.ofFn_succ (f := fun i => (x i).val)).symm⟩

theorem in_vec {v : Vec} (hv : v ∈ tuples d k) : ∃ x : Fin k → Fin d, vec x = v := by
  induction k generalizing v with
  | zero =>
    simp [tuples] at hv
    exact ⟨Fin.elim0,by simp [vec,hv]⟩
  | succ k ih =>
    change v ∈ (List.range d).flatMap (fun a => (tuples d k).map (fun v => a::v)) at hv
    obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨x,rfl⟩ := ih hu
    refine ⟨Fin.cons (α := fun _ => Fin d) ⟨a,List.mem_range.mp ha⟩ x,?_⟩
    simp [vec,List.ofFn_succ]

theorem range_map {α : Type} (f : ℕ → α) (n : ℕ) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem (by simp)
  intro i h h'
  simp

def ink (c : Paint) (v : Vec) : Option Bool := (List.lookup v c).getD none
def points (k : ℕ) (hd : 0 < d) : List (Fin k → Fin d) :=
  (tuples d k).map (fun v i => ⟨v.getD i.val 0 % d, Nat.mod_lt _ hd⟩)

theorem points_all (hd : 0 < d) (x : Fin k → Fin d) : x ∈ points k hd := by
  refine List.mem_map.mpr ⟨_,vec_in x,?_⟩
  funext i; apply Fin.ext
  exact (congrArg (· % d) (get_ofFn (fun j => (x j).val) i 0)).trans
    (Nat.mod_eq_of_lt (x i).isLt)

def view (hd : 0 < d) (c : Mark k d) : Paint :=
  (points k hd).map (fun x => (vec x,(c x).map bit))

theorem lookup_view (l : List (Fin k → Fin d)) (c : Mark k d) (x : Fin k → Fin d)
    (hx : x ∈ l) :
    List.lookup (vec x) (l.map (fun a => (vec a,(c a).map bit))) = some ((c x).map bit) := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.map_cons]
    by_cases h : x = y
    · subst y; exact List.lookup_cons_self
    · have h' : (vec x == vec y) = false := by simp [vec_injective.ne h]
      rw [List.lookup_cons,h']
      exact ih ((List.mem_cons.mp hx).resolve_left h)

theorem ink_view (hd : 0 < d) (c : Mark k d) (x : Fin k → Fin d) :
    ink (view hd c) (vec x) = (c x).map bit := by
  rw [ink,view,lookup_view _ c x (points_all _ x)]; rfl

def inkAt (c : Paint) : Mark k d := fun x => (ink c (vec x)).map fromBit

@[simp] theorem ink_recover (c : Paint) (x : Fin k → Fin d) :
    (inkAt c x).map bit = ink c (vec x) := by
  unfold inkAt
  cases ink c (vec x) <;> simp only [Option.map_none,Option.map_some,bit_from]

theorem ink_inj : Function.Injective (Option.map bit) := by
  intro x y h
  cases x <;> cases y <;> simp_all [bit_inj.eq_iff]

def sw (s : Moves) (i x a : ℕ) : ℕ := ((s.getD i []).getD x []).getD a 0
def display (s : Switch k n d) : Moves :=
  List.ofFn fun i => List.ofFn fun x => List.ofFn fun a => (s i x a).val

theorem sw_display (s : Switch k n d) (i : Fin k) (x : Fin n) (a : Fin d) :
    sw (display s) i x a = (s i x a).val := by simp only [sw,display,get_ofFn]

end XG.Wire
