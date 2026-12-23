import EraseSpec

/-! The origin is encoded by zero. Every valid raw input comes from a
pointed table, and growth commutes with erasing the finite indices. -/
namespace XG.Marked
open XG.LiftRun
variable {k m n : ℕ}

theorem wrap_raw (w : Letters m) :
    (wrap w).map Wire.erase = rawWrap (w.map Wire.erase) := by
  unfold wrap rawWrap
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨e,b⟩ := p
    rw [List.flatMap_cons,List.map_append,ih,List.map_cons,List.flatMap_cons]
    cases b <;> rfl

private theorem grow_row (q : Table k m n) (i : Fin k) :
    List.ofFn (fun e => (grow q i e).val) =
      0 :: List.ofFn (fun e => (base q i e).val) := by
  rw [List.ofFn_succ]
  simp [grow]

theorem grow_input (q : Table k m n) (t : ℕ) (w : Letters m) :
    growRaw (input q t w) = LiftRun.pack (grow q) t (wrap w) := by
  simp only [growRaw,input,LiftRun.pack,target,source,wrap_raw,List.map_ofFn,
    Function.comp_def,grow_row]

theorem valid_input (q : Table k m n) (t : ℕ) (w : Letters m) (ht : 2 ≤ t) :
    Valid (input q t w) :=
  ⟨Nat.succ_pos n,LiftRun.pack_ok (base q) t w ht⟩

private theorem pointed_pack (q : XG.Table k m n) (hn : 0 < n) (t : ℕ) (w : Letters m) :
    ∃ s, ∃ r : Table k m s, input r t w = LiftRun.pack q t w := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    let f : Fin (n+1) → Option (Fin n) := Fin.cases none some
    have hf (x : Fin (n+1)) : tag (f x) = x := by
      cases x using Fin.cases <;> rfl
    let r : Table k m n := fun i e => f (q i e)
    have hr : base r = q := funext fun i => funext fun e => hf (q i e)
    exact ⟨n,r,by rw [input,hr]⟩

theorem valid_iff (a : LiftRun.Raw) :
    Valid a ↔ ∃ k m n, ∃ q : Table k m n, ∃ t, ∃ w : Letters m,
      2 ≤ t ∧ input q t w = a := by
  constructor
  · intro h
    obtain ⟨n,q,he⟩ := pointed_pack (Wire.table (data a) h.2.2.1) h.1
      (target a) (typed a h.2.2.2)
    exact ⟨a.1,a.2.1,n,q,target a,typed a h.2.2.2,h.2.1,he.trans (LiftRun.pack_table a h.2)⟩
  · rintro ⟨k,m,n,q,t,w,ht,rfl⟩
    exact valid_input q t w ht

#print axioms wrap_raw
#print axioms grow_input
#print axioms valid_input
#print axioms valid_iff
end XG.Marked
