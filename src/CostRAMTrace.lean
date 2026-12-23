import CostRAMTime

/-!
Length of a trace actually returned by the interpreter. A stand-alone
gate event can have zero work, so the estimate uses the construction of
the run. A scalar operation also writes its result, paying for both
events even when the circuit has no gates.
-/

namespace Bits.RAM
variable {w n k l : ℕ} {H : Heap w} {Q R : Heap w → Type}
  {x y z : D} {xs : List D} {f g h : D → D}

def Run.Metered (r : Run H n Q) : Prop := r.events.length ≤ r.work

namespace Run.Metered
variable {r : Run H n Q}

theorem pure (a : Q H) : (Run.pure a).Metered := Nat.zero_le _

theorem weaken (hr : r.Metered) {h : n ≤ k} : (r.weaken h).Metered := hr

theorem finish (hr : r.Metered) {u : R r.heap} : (r.finish u).Metered := hr

theorem follow (hr : r.Metered) {t : Run r.heap k R} (ht : t.Metered) :
    (r.follow t).Metered := by
  change (r.events ++ t.events).length ≤ r.work + t.work
  rw [List.length_append]
  exact Nat.add_le_add hr ht

theorem tick (hr : r.Metered) {t : ℕ} {ev : Event} {he : Trace w H H t [ev]}
    (ht : 1 ≤ t) : (r.tick t ev he).Metered :=
  Nat.add_le_add hr ht

theorem instr (hr : r.Metered) {h : n + dispatch w ≤ k} : (r.instr h).Metered :=
  hr.tick (he := .visit H) (show 0 < 128 * (w+1)^2 by positivity)

theorem number (H : Heap w) (i : ℕ) (hi : i < 2^w) :
    (RAM.number H i hi).Metered :=
  show 1 ≤ 2 by decide

theorem pair (a : Ptr H x) (b : Ptr H y) : (RAM.pair a b).Metered :=
  show 1 ≤ 3 by decide

theorem array (a : Refs H xs) : (RAM.array a).Metered :=
  show 1 ≤ a.ids.length+2 by omega

theorem scalar (lib : Library w) (o : Op) (a : Ptr H x) (b : Ptr H y) (c : Ptr H z) :
    (RAM.scalar lib o a b c).Metered :=
  show 2 ≤ 2 + (lib.entry o).1.gates.length from Nat.le_add_right _ _

end Run.Metered

theorem counters_metered (H : Heap w) (ks : List ℕ) (hk : ∀ i ∈ ks, i < w) :
    (counters H ks hk).Metered := by
  induction ks generalizing H with
  | nil =>
    rw [counters]
    exact .pure _
  | cons i is ih =>
    rw [counters]
    exact .weaken (.follow (.number _ _ _) (.finish (ih _ _)))

mutual
theorem load_metered (H : Heap w) (x : D) (hx : Small w x) :
    (load H x hx).Metered := by
  cases x with
  | n i =>
    rw [load]
    exact .weaken (.number _ _ _)
  | p a b =>
    rw [load]
    exact .weaken (.follow (load_metered H a _) (.follow (load_metered _ b _) (.pair _ _)))
  | a as =>
    rw [load]
    exact .weaken (.follow (loadList_metered H as _) (.array _))

theorem loadList_metered (H : Heap w) (xs : List D) (hx : ∀ x ∈ xs, Small w x) :
    (loadList H xs hx).Metered := by
  cases xs with
  | nil =>
    rw [loadList]
    exact .pure _
  | cons x xs =>
    rw [loadList]
    exact .weaken (.follow (load_metered H x _) (.finish (loadList_metered _ xs _)))
end

def Program.Metered (p : Program w n f) : Prop :=
  ∀ {H : Heap w} {x : D} (u : Ptr H x), (p.run u).Metered

theorem mapCore_metered {b : Program w n f} (hb : b.Metered) (env : Ptr H x)
    (ids : List ℕ) (hi : ∀ i ∈ ids, i < H.next) : (mapCore b env ids hi).Metered := by
  induction ids generalizing H x with
  | nil =>
    rw [mapCore]
    exact .weaken (.pure _)
  | cons i is ih =>
    rw [mapCore]
    exact .weaken (.tick (.follow (.follow (.pair _ _) (hb _)) (.finish (ih _ _))) (by decide))

theorem mapLoop_metered {b : Program w n f} (hb : b.Metered) (env : Ptr H x)
    (src : Refs H xs) (hs : xs.length ≤ w) :
    (mapLoop b env src hs).Metered := by
  unfold mapLoop
  exact .weaken (.finish (mapCore_metered hb _ _ _))

theorem foldCore_metered {b : Program w n f} (hb : b.Metered) (env : Ptr H x)
    (acc : Ptr H z) (ids : List ℕ) (hi : ∀ i ∈ ids, i < H.next) :
    (foldCore b env acc ids hi).Metered := by
  induction ids generalizing H x z with
  | nil =>
    rw [foldCore]
    exact .weaken (.pure _)
  | cons i is ih =>
    rw [foldCore]
    exact .weaken (.tick
      (.follow (.follow (.pair _ _) (.follow (.pair _ _) (hb _))) (.finish (ih _ _ _)))
      (by decide))

theorem foldLoop_metered {b : Program w n f} (hb : b.Metered) (env : Ptr H x)
    (acc : Ptr H z) (src : Refs H xs) (hs : xs.length ≤ w) :
    (foldLoop b env acc src hs).Metered := by
  unfold foldLoop
  exact .weaken (.finish (foldCore_metered hb _ _ _ _))

theorem iterCore_metered {b : Program w n f} (hb : b.Metered) (env : Ptr H x)
    (acc : Ptr H z) (k : ℕ) : (iterCore b env acc k).Metered := by
  induction k generalizing H x z with
  | zero =>
    rw [iterCore]
    exact .weaken (.pure _)
  | succ k ih =>
    rw [iterCore]
    exact .weaken (.tick (.follow (.follow (.pair _ _) (hb _)) (.finish (ih _ _))) (by decide))

theorem library_metered (hw : 8 ≤ w) (lib : Library w) (p : P) :
    (usingLibrary hw lib p).Metered := by
  induction p with
  | var | zero =>
    intro H x u
    simp only [usingLibrary, Program.var, Program.zero]
    exact .instr (.pure _)
  | one =>
    intro H x u
    simp only [usingLibrary, Program.one]
    exact .instr (.number _ _ _)
  | pair a b ha hb =>
    intro H x u
    simp only [usingLibrary, Program.mkPair]
    exact .instr (.follow (ha _) (.follow (hb _) (.pair _ _)))
  | left a ha | right a ha =>
    intro H x u
    simp only [usingLibrary, Program.left, Program.right]
    exact .instr (.finish (ha _))
  | «calc» o a b c ha hb hc =>
    intro H x u
    simp only [usingLibrary, Program.compute]
    exact .instr (.follow (ha _) (.follow (hb _) (.follow (hc _) (.scalar _ _ _ _ _))))
  | idx a b ha hb =>
    intro H x u
    simp only [usingLibrary, Program.idx]
    exact .instr (.follow (ha _) (.finish (hb _)))
  | len a ha =>
    intro H x u
    simp only [usingLibrary, Program.len]
    exact .instr (.follow (ha _) (.finish (.number _ _ _)))
  | tab a b ha hb =>
    intro H x u
    simp only [usingLibrary, Program.tab]
    exact .instr (.follow (ha _) (.follow (counters_metered _ _ _)
      (.follow (mapLoop_metered hb _ _ _) (.finish (.array _)))))
  | map a b ha hb =>
    intro H x u
    simp only [usingLibrary, Program.map]
    exact .instr (.follow (ha _) (.follow (mapLoop_metered hb _ _ _) (.array _)))
  | fold a b c ha hb hc =>
    intro H x u
    simp only [usingLibrary, Program.fold]
    exact .instr (.follow (ha _) (.follow (hb _) (foldLoop_metered hc _ _ _ _)))
  | iter a b c ha hb hc =>
    intro H x u
    simp only [usingLibrary, Program.iter]
    exact .instr (.follow (ha _) (.follow (hb _) (.finish (iterCore_metered hc _ _ _))))
  | cat a b ha hb =>
    intro H x u
    simp only [usingLibrary, Program.cat]
    exact .instr (.follow (ha _) (.follow (hb _) (.array _)))
  | single a ha | flat a ha =>
    intro H x u
    simp only [usingLibrary, Program.single, Program.flat]
    exact .instr (.follow (ha _) (.array _))
  | share a b ha hb =>
    intro H x u
    simp only [usingLibrary, Program.share]
    exact .instr (.follow (ha _) (.follow (.pair _ _) (hb _)))
  | comp a b ha hb =>
    intro H x u
    simp only [usingLibrary, Program.comp]
    exact .instr (.follow (ha _) (hb _))
  | choose a b c ha hb hc =>
    intro H x u
    simp only [usingLibrary, Program.choose]
    split
    · exact .instr (.follow (ha _) (.finish (hb _)))
    · exact .instr (.follow (ha _) (.finish (hc _)))

theorem execute_metered (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) :
    (execute p w hw x hx).Metered :=
  .follow (load_metered _ _ _) (library_metered hw (prepare w) p _)

theorem events_le_work (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x) :
    (runRAM p w hw x hx).events.length ≤
      ((runRAM p w hw x hx).events.map (Event.units w)).sum := by
  let r := execute p w hw x hx
  exact (show r.events.length ≤ r.work from execute_metered p w hw x hx).trans_eq
    r.trace.receipt.1.symm

end Bits.RAM

