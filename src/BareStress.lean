import BareCode

/-! A stress test for sharing. At each step, the accumulator becomes
a pair of two pointers to the old accumulator. The last map ignores
the pair. We compute the raw traffic for every input, exactly. -/
namespace Bits.Bare.Stress
open RAM (Cell Raw Library dispatch)

def duplicate : P := .pair (.right .var) (.right .var)
def tree : P := .iter (.len .var) .zero duplicate
def program : P := .map (.single tree) .zero

variable {α β : Type}

private theorem work_ret (M : Raw) (x : α) (w : ℕ) :
    (Result.ret M x).work w = 0 := rfl
private theorem work_then (a : Result α) (b : Result β) (w : ℕ) :
    (a.thenR b).work w = a.work w + b.work w := by
  simp only [Result.thenR, Result.work, List.map_append, List.sum_append]
private theorem work_finish (a : Result α) (x : β) (w : ℕ) :
    (a.finish x).work w = a.work w := rfl
private theorem work_add (M : Raw) (c : Cell) (w : ℕ) :
    (add M c).work w = c.size := by
  simp only [Result.work, add, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, RAM.Event.units]
private theorem work_tick (a : Result α) (e : RAM.Event) (w : ℕ) :
    (a.tick e).work w = e.units w + a.work w := rfl
private theorem work_instr (a : Result α) (w : ℕ) :
    a.instr.work w = dispatch w + a.work w := rfl
private theorem work_counters (M : Raw) (l : List ℕ) (w : ℕ) :
    (counters M l).work w = 2*l.length := by
  induction l generalizing M with
  | nil => simp only [counters, work_ret, List.length_nil, Nat.mul_zero]
  | cons i l ih =>
    rw [counters, work_then, work_finish, work_add, ih, Cell.size, List.length_cons]
    omega

private theorem next_counters (M : Raw) (l : List ℕ) :
    (counters M l).mem.next = M.next + 2*l.length ∧ (counters M l).out.length = l.length := by
  induction l generalizing M with
  | nil => simp [counters, Result.ret]
  | cons i l ih =>
    let r := add M (.num i)
    obtain ⟨hn, ho⟩ := ih r.mem
    change (counters r.mem l).mem.next = _ ∧ (r.out :: (counters r.mem l).out).length = _
    simp only [hn, List.length_cons, ho]
    have hr : r.mem.next = M.next+2 := rfl
    rw [hr]
    exact ⟨by omega, trivial⟩

private theorem load_summary (w : ℕ) (l : List Bool) :
    let a := loadBits l
    a.work w = 3*l.length+2 ∧ a.mem.next = 3*l.length+4 ∧ a.cell.items.length = l.length := by
  obtain ⟨hn, ho⟩ := next_counters start (l.map Bool.toNat)
  rw [List.length_map] at hn ho
  change _ = 2 + _ at hn
  dsimp only [loadBits]
  refine ⟨?_, ?_, ?_⟩
  · rw [work_then, work_counters, work_add, Cell.size, ho, List.length_map]
    omega
  · simp only [Result.thenR, add, Cell.size, hn, ho]
    omega
  · simp only [Result.cell, Result.thenR, add, ite_true, Cell.items, ho]

private theorem iter_summary (w : ℕ) (lib : Library w) (M : Raw) (v a n : ℕ) :
    let r := iterLoop (code w lib duplicate) M v a n
    r.work w = n*(5*dispatch w+35) ∧ r.mem.next = M.next + 6*n := by
  induction n generalizing M a with
  | zero =>
    simp only [iterLoop, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    let p := add M (.pair v a)
    let r := p.thenR (code w lib duplicate p.mem p.out)
    have hw : r.work w = 5*dispatch w+6 := by
      simp only [r, p, duplicate, code, work_then, work_add, work_instr, work_finish,
        work_ret, Cell.size]
      omega
    have hn : r.mem.next = M.next + 6 := rfl
    obtain ⟨hm, hk⟩ := ih r.mem r.out
    change ((r.thenR (iterLoop (code w lib duplicate) r.mem v r.out n)).tick (.cycle 29)).work w =
      _ ∧ (iterLoop (code w lib duplicate) r.mem v r.out n).mem.next = _
    rw [work_tick, work_then, hw, hm, hk, hn, RAM.Event.units, Nat.succ_mul n]
    omega

private theorem tree_summary (w : ℕ) (lib : Library w) (M : Raw) (v n : ℕ)
    (hlen : (M.read v).items.length = n) (hw : n ≤ w) :
    let r := code w lib tree M v
    r.work w = 4*dispatch w + 2 + n*(5*dispatch w+35) ∧
    r.mem.next = M.next + 2 + 6*n := by
  let a := code w lib (.len .var) M v
  let b := code w lib .zero a.mem v
  have ha : a.cell.value = n := by
    simp only [a, code, Result.cell, Result.instr, Result.tick, Result.thenR, Result.ret, add,
      ite_true, Cell.value, hlen, min_eq_left hw]
  have hb : b.mem.next = M.next + 2 := rfl
  have hc : a.work w = 2*dispatch w+2 := by
    simp only [a, code, work_instr, work_then, work_ret, work_add, Cell.size]
    omega
  have hd : b.work w = dispatch w := by simp only [b, code, work_instr, work_ret, Nat.add_zero]
  let r := iterLoop (code w lib duplicate) b.mem v b.out (min a.cell.value w)
  have he : r.work w = n*(5*dispatch w+35) ∧ r.mem.next = M.next + 2 + 6*n := by
    dsimp only [r]
    rw [ha, min_eq_left hw, ← hb]
    exact iter_summary _ _ _ _ _ _
  change (a.thenR (b.thenR r)).instr.work w = _ ∧ r.mem.next = _
  rw [work_instr, work_then, work_then, hc, hd, he.1, he.2]
  omega

private theorem map_summary (w : ℕ) (lib : Library w) (M : Raw) (v n : ℕ)
    (hlen : (M.read v).items.length = n) (hw : n ≤ w) (hp : 0 < w) :
    let r := code w lib program M v
    r.work w = (5*n+7)*dispatch w + 35*n + 40 ∧
    r.mem.next = M.next + 6*n + 11 ∧ r.out = M.next + 6*n + 8 ∧
    r.cell = .array [0] := by
  let a := code w lib tree M v
  let b := code w lib (.single tree) M v
  have ha := tree_summary w lib M v n hlen hw
  change a.work w = _ ∧ a.mem.next = _ at ha
  have hb : b.work w = dispatch w + a.work w + 3 := by
    change (a.thenR (add a.mem (.array [a.out]))).instr.work w = _
    rw [work_instr, work_then, work_add, Cell.size]
    simp only [List.length_singleton]
    omega
  have hm : b.mem.next = a.mem.next + 3 := rfl
  have hx : b.cell.items.take w = [a.out] := by
    change (a.thenR (add a.mem (.array [a.out]))).instr.cell.items.take w = _
    simp only [Result.cell, Result.instr, Result.tick, Result.thenR, add, ite_true, Cell.items]
    exact List.take_of_length_le hp
  let c := mapLoop (code w lib .zero) b.mem v (b.cell.items.take w)
  have hc : c.work w = dispatch w + 32 ∧ c.mem.next = b.mem.next + 3 ∧ c.out = [0] := by
    dsimp only [c]
    rw [hx, mapLoop]
    refine ⟨?_, rfl, rfl⟩
    simp only [mapLoop, code, work_tick, RAM.Event.units, work_instr, work_then,
      work_finish, work_add, Cell.size, work_ret]
    omega
  let d := add c.mem (.array c.out)
  have hd : d.work w = 3 := by rw [work_add, Cell.size, hc.2.2]; rfl
  change (b.thenR (c.thenR d)).instr.work w = _ ∧ d.mem.next = _ ∧ d.out = _ ∧ d.cell = _
  rw [work_instr, work_then, work_then, hb, hc.1, hd, ha.1]
  refine ⟨by ring, ?_, ?_, ?_⟩
  · simp only [d, add, Cell.size, hc.2.1, hc.2.2, hm, ha.2, List.length_singleton]
    omega
  · change c.mem.next = _
    rw [hc.2.1, hm, ha.2]
    omega
  · simp only [d, Result.cell, add, ite_true, hc.2.2]

/-- The measured work, total number of allocated slots, answer address
and answer block are independent of the bit pattern. Work includes the
initial load and excludes the external library preparation. -/
theorem exact (w : ℕ) (l : List Bool) (hw : l.length ≤ w) (hp : 0 < w) :
    let n := l.length
    let r := execute program w l
    r.work w = (5*n+7)*dispatch w + 38*n + 42 ∧
    r.mem.next = 9*n+15 ∧ r.out = 9*n+12 ∧ r.cell = .array [0] := by
  let a := loadBits l
  let b := code w (RAM.prepare w) program a.mem a.out
  obtain ⟨hl, hm, hx⟩ := load_summary w l
  change a.work w = _ at hl
  change a.mem.next = _ at hm
  obtain ⟨hc, hn, ho, hr⟩ := map_summary w (RAM.prepare w) a.mem a.out l.length hx hw hp
  change (a.thenR b).work w = _ ∧ b.mem.next = _ ∧ b.out = _ ∧ b.cell = _
  rw [work_then]
  exact ⟨by rw [hl, hc]; omega, by rw [hn, hm]; omega, by rw [ho, hm]; omega, hr⟩

/-- Count the leaves in a fully expanded pair value. This function
is for the semantic comparison only. The interpreter never calls it. -/
def leaves : D → ℕ
  | .p x y => leaves x + leaves y
  | _ => 1

private theorem double_count (n : ℕ) :
    leaves ((fun x : D => D.p x x)^[n] (.n 0)) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', leaves, ih, Nat.pow_succ, Nat.mul_two]

/-- The fully expanded denotation of
the intermediate tree contains exponentially many occurrences of zero. -/
theorem expanded (w : ℕ) (xs : List D) (hw : xs.length ≤ w) :
    leaves (tree.run w (.a xs)) = 2^xs.length := by
  simp only [tree, duplicate, P.run, D.arr, D.num, D.snd, min_eq_left hw]
  exact double_count _


/-- Follow the shared accumulator backwards through the final raw heap.
Every pair has two copies of the same, strictly smaller address. -/
def chain (M : Raw) : ℕ → ℕ → Prop
  | 0, i => i = 0 ∧ M.read i = .num 0
  | n+1, i => ∃ j, j < i ∧ M.read i = .pair j j ∧ chain M n j

private theorem chain_keep {M : Raw} {n i : ℕ} (a : chain M n i) (hi : i < M.next)
    (c : Cell) : chain (add M c).mem n i := by
  induction n generalizing i with
  | zero =>
    rw [chain] at a ⊢
    exact ⟨a.1, by simp only [add, ite_eq_right hi.ne, a.2]⟩
  | succ n ih =>
    rw [chain] at a ⊢
    obtain ⟨j,hj,h,x⟩ := a
    exact ⟨j,hj,by simp only [add, ite_eq_right hi.ne,h], ih x (hj.trans hi)⟩

private theorem zero_counters (M : Raw) (h : M.read 0 = .num 0) (hp : 0 < M.next)
    (l : List ℕ) : (counters M l).mem.read 0 = .num 0 := by
  induction l generalizing M with
  | nil => exact h
  | cons i l ih =>
    let m := (add M (.num i)).mem
    have hm : m.read 0 = .num 0 := by simp only [m, add, ite_eq_right hp.ne, h]
    exact ih m hm (hp.trans_le (Nat.le_add_right _ _))

private theorem iter_chain (w : ℕ) (lib : Library w) (M : Raw) (v a k n : ℕ)
    (h : chain M k a) (ha : a < M.next) :
    let r := iterLoop (code w lib duplicate) M v a n
    chain r.mem (k+n) r.out ∧ r.out < r.mem.next := by
  induction n generalizing k a M with
  | zero => exact ⟨h, ha⟩
  | succ n ih =>
    let p := add M (.pair v a)
    let b := code w lib duplicate p.mem p.out
    have hb : b.mem = (add p.mem (.pair a a)).mem := by
      simp only [b, p, duplicate, code, Result.thenR, Result.cell, Result.finish,
        Result.instr, Result.tick, Result.ret, add, ite_true, Cell.right]
    have hp : a < p.mem.next := ha.trans_le (Nat.le_add_right _ _)
    have hbp : chain b.mem (k+1) b.out := by
      rw [chain, hb]
      refine ⟨a, hp, ?_, chain_keep (chain_keep h ha _) hp _⟩
      change (add p.mem (.pair a a)).mem.read p.mem.next = _
      simp only [add, ite_true]
    have hbo : b.out < b.mem.next := by
      change p.mem.next < p.mem.next + 3
      omega
    rw [show k + (n+1) = k+1+n by omega]
    exact ih b.mem b.out (k+1) hbp hbo

private theorem tree_chain (w : ℕ) (lib : Library w) (M : Raw) (v n : ℕ)
    (hlen : (M.read v).items.length = n) (hw : n ≤ w)
    (h0 : M.read 0 = .num 0) (hp : 0 < M.next) :
    let r := code w lib tree M v
    chain r.mem n r.out ∧ r.out < r.mem.next := by
  let a := code w lib (.len .var) M v
  have ha : a.cell.value = n := by
    simp only [a, code, Result.cell, Result.instr, Result.tick, Result.thenR, Result.ret, add,
      ite_true, Cell.value, hlen, min_eq_left hw]
  have hc : chain a.mem 0 0 := chain_keep (M := M) (by exact ⟨rfl,h0⟩) hp
    (.num (min (M.read v).items.length w))
  let r := iterLoop (code w lib duplicate) a.mem v 0 (min a.cell.value w)
  change chain r.mem n r.out ∧ r.out < r.mem.next
  dsimp only [r]
  rw [ha, min_eq_left hw]
  have h := iter_chain w lib a.mem v 0 0 n hc (hp.trans_le (Nat.le_add_right _ _))
  rwa [Nat.zero_add] at h

private theorem program_chain (w : ℕ) (lib : Library w) (M : Raw) (v n : ℕ)
    (hlen : (M.read v).items.length = n) (hw : n ≤ w) (hpos : 0 < w)
    (h0 : M.read 0 = .num 0) (hp : 0 < M.next) :
    let r := code w lib program M v
    ∃ a : ℕ, r.mem.read (M.next + 2 + 6*n) = .array [a] ∧ chain r.mem n a := by
  let t := code w lib tree M v
  let b := code w lib (.single tree) M v
  let p := add b.mem (.pair v t.out)
  let d := add p.mem (.array [0])
  have hx : b.cell.items.take w = [t.out] := by
    change (t.thenR (add t.mem (.array [t.out]))).instr.cell.items.take w = _
    simp only [Result.cell, Result.instr, Result.tick, Result.thenR, add, ite_true, Cell.items]
    exact List.take_of_length_le hpos
  have hd : (code w lib program M v).mem = d.mem := by
    let m := mapLoop (code w lib .zero) b.mem v (b.cell.items.take w)
    change (add m.mem (.array m.out)).mem = d.mem
    dsimp only [m]
    rw [hx]
    rfl
  have hn : t.mem.next = M.next + 2 + 6*n := (tree_summary w lib M v n hlen hw).2
  obtain ⟨ht,hi⟩ := tree_chain w lib M v n hlen hw h0 hp
  have hb : chain b.mem n t.out := chain_keep ht hi (.array [t.out])
  have hb' : t.out < b.mem.next := hi.trans_le (Nat.le_add_right _ _)
  have hp' : t.out < p.mem.next := hb'.trans_le (Nat.le_add_right _ _)
  dsimp only
  rw [hd, ← hn]
  refine ⟨t.out, ?_, chain_keep (chain_keep hb hb' (.pair v t.out)) hp' (.array [0])⟩
  have hu : t.mem.next ≠ b.mem.next := (Nat.lt_add_of_pos_right (by decide : 0 < 3)).ne
  have hv : t.mem.next ≠ p.mem.next := (Nat.lt_add_of_pos_right (by decide : 0 < 6)).ne
  change (if t.mem.next = p.mem.next then Cell.array [0] else
    if t.mem.next = b.mem.next then Cell.pair v t.out else
    if t.mem.next = t.mem.next then Cell.array [t.out] else t.mem.read t.mem.next) = _
  rw [ite_eq_right hv, ite_eq_right hu, ite_eq_left rfl]

/-- Every old accumulator is still present in the final raw heap.
The singleton array points to the last accumulator. -/
theorem aliases (w : ℕ) (l : List Bool) (hw : l.length ≤ w) (hp : 0 < w) :
    let r := execute program w l
    ∃ a : ℕ, r.mem.read (9*l.length+6) = .array [a] ∧ chain r.mem l.length a := by
  let t := loadBits l
  let c := counters start (l.map Bool.toNat)
  obtain ⟨_, hn, hx⟩ := load_summary w l
  change t.mem.next = _ at hn
  have hz : c.mem.read 0 = .num 0 := zero_counters start rfl (by decide) _
  have hc : 0 < c.mem.next := by
    dsimp only [c]
    rw [(next_counters _ _).1]
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_right _ _)
  have ht : t.mem.read 0 = .num 0 := by
    change (add c.mem (.array c.out)).mem.read 0 = _
    simp only [add, ite_eq_right hc.ne, hz]
  rw [show 9*l.length+6 = t.mem.next + 2 + 6*l.length by omega]
  exact program_chain w (RAM.prepare w) t.mem t.out l.length hx hw hp ht (by omega)

#print axioms aliases

#print axioms exact
#print axioms expanded
end Bits.Bare.Stress
