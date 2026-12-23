import BareErase

/-! The address-only loops preserve the heap, every output address and the
ordered list of events. In each recursive call, old addresses remain valid
by monotonicity of the allocation frontier. -/
namespace Bits.Bare
open RAM
variable {w n : ℕ} {f : D → D} {p : Prog} {b : Program w n f}

theorem counters_eq (H : Heap w) (ks : List ℕ) (hk : ∀ i ∈ ks, i < w) :
    counters H.raw ks = many (RAM.counters H ks hk) := by
  induction ks generalizing H with
  | nil => rw [counters,RAM.counters]; rfl
  | cons i is ih =>
    let a := number H i (lt_trans (hk _ (List.mem_cons_self)) (width_lt _))
    have ht (j : ℕ) (hj : j ∈ is) := hk j (List.mem_cons_of_mem _ hj)
    have h : counters (add H.raw (.num i)).mem is = many (RAM.counters a.heap is ht) :=
      ih a.heap ht
    rw [counters,RAM.counters,h]
    rfl

private theorem mapCore_eq (hb : Agrees p b) {H : Heap w} {x : D} (env : Ptr H x)
    (ids : List ℕ) (hi : ∀ i ∈ ids, i < H.next) :
    mapLoop p H.raw env.addr ids = many (RAM.mapCore b env ids hi) := by
  induction ids generalizing H with
  | nil => rw [mapLoop,RAM.mapCore]; rfl
  | cons i is ih =>
    let a := pair env (⟨i,hi i List.mem_cons_self,rfl⟩ : Ptr H (H.names i))
    let r := a.follow (b.run a.out)
    have ht (j : ℕ) (hj : j ∈ is) :=
      lt_of_lt_of_le (hi j (List.mem_cons_of_mem _ hj)) r.ext.more
    have ha : add H.raw (.pair env.addr i) = one a := rfl
    have hr : p (one a).mem (one a).out = one (b.run a.out) := hb a.out
    have hs : mapLoop p ((one a).thenR (one (b.run a.out))).mem env.addr is =
        many (RAM.mapCore b (r.keep env) is ht) := ih (r.keep env) ht
    rw [mapLoop,RAM.mapCore,ha,hr,hs]
    rfl

theorem map_eq (hb : Agrees p b) {H : Heap w} {x : D} {xs : List D}
    (env : Ptr H x) (src : Refs H xs) (hs : xs.length ≤ w) :
    mapLoop p H.raw env.addr src.ids = many (RAM.mapLoop b env src hs) :=
  mapCore_eq hb env src.ids src.range

private theorem foldCore_eq (hb : Agrees p b) {H : Heap w} {x z : D}
    (env : Ptr H x) (acc : Ptr H z) (ids : List ℕ) (hi : ∀ i ∈ ids, i < H.next) :
    foldLoop p H.raw env.addr acc.addr ids = one (RAM.foldCore b env acc ids hi) := by
  induction ids generalizing H z with
  | nil => rw [foldLoop,RAM.foldCore]; rfl
  | cons i is ih =>
    let a := pair acc (⟨i,hi i List.mem_cons_self,rfl⟩ : Ptr H (H.names i))
    let c := pair (a.keep env) a.out
    let r := a.follow (c.follow (b.run c.out))
    have ht (j : ℕ) (hj : j ∈ is) :=
      lt_of_lt_of_le (hi j (List.mem_cons_of_mem _ hj)) r.ext.more
    have ha : add H.raw (.pair acc.addr i) = one a := rfl
    have hc : add (one a).mem (.pair env.addr (one a).out) = one c := rfl
    have hr : p (one c).mem (one c).out = one (b.run c.out) := hb c.out
    have he : (one a).thenR ((one c).thenR (one (b.run c.out))) = one r := rfl
    have hs : foldLoop p (one r).mem env.addr (one r).out is =
        one (RAM.foldCore b (r.keep env) r.out is ht) := ih (r.keep env) r.out ht
    rw [foldLoop,RAM.foldCore,ha,hc,hr,he,hs]
    rfl

theorem fold_eq (hb : Agrees p b) {H : Heap w} {x z : D} {xs : List D}
    (env : Ptr H x) (acc : Ptr H z) (src : Refs H xs) (hs : xs.length ≤ w) :
    foldLoop p H.raw env.addr acc.addr src.ids = one (RAM.foldLoop b env acc src hs) :=
  foldCore_eq hb env acc src.ids src.range

theorem iter_eq (hb : Agrees p b) {H : Heap w} {x z : D}
    (env : Ptr H x) (acc : Ptr H z) (k : ℕ) :
    iterLoop p H.raw env.addr acc.addr k = one (RAM.iterCore b env acc k) := by
  induction k generalizing H z with
  | zero => rw [iterLoop,RAM.iterCore]; rfl
  | succ k ih =>
    let a := pair env acc
    let r := a.follow (b.run a.out)
    have ha : add H.raw (.pair env.addr acc.addr) = one a := rfl
    have hr : p (one a).mem (one a).out = one (b.run a.out) := hb a.out
    have he : (one a).thenR (one (b.run a.out)) = one r := rfl
    have hs : iterLoop p (one r).mem env.addr (one r).out k =
        one (RAM.iterCore b (r.keep env) r.out k) := ih (r.keep env) r.out
    rw [iterLoop,RAM.iterCore,ha,hr,he,hs]
    rfl

#print axioms counters_eq
#print axioms map_eq
#print axioms fold_eq
#print axioms iter_eq
end Bits.Bare
