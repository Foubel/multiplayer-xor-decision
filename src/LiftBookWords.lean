import LiftBookData
import LiftNegative

/-! Transporting encoded letters, including inverse signs, through a
representation of a finite multiplication table. Each column and the
whole input word use the same assignment of group elements. -/
namespace XG.LiftRun.Book

def vec {k : ℕ} {G : Type} (σ : G → ℕ) (x : Fin k → G) : Vec :=
  List.ofFn fun i => σ (x i)

variable {k m n : ℕ} {b : RawGroup} {G : Type} [Group G] {σ : G → ℕ}
  (h : Rep b σ)

include h in
theorem assign (n : ℕ) (u : Vec) (hu : ∀ i < n, tag u i < order b) :
    ∃ f : FreeGroup (Fin n) →* G, ∀ i : Fin n, tag u i.val = σ (f (FreeGroup.of i)) := by
  choose g hg using fun i : Fin n => h.surj _ (hu i i.isLt)
  refine ⟨FreeGroup.lift g,fun i => ?_⟩
  rw [FreeGroup.lift_apply_of,hg]

variable (q : Table k m n) (t : ℕ) (w : Letters m) (u : Vec)
  (f : FreeGroup (Fin n) →* G)
  (hf : ∀ i : Fin n, tag u i.val = σ (f (FreeGroup.of i)))

private theorem ask_eq (i : Fin k) (e : Fin m) :
    Wire.ask (data (pack q t w)) i.val e.val = (q i e).val :=
  Wire.ask_pack q (fun _ => 0) i e

private theorem read_eq (i : Fin k) :
    Wire.read (data (pack q t w)) (source (pack q t w)) i.val =
      (w.map fun z => (q i z.1,z.2)).map Wire.erase := by
  change Wire.read _ (w.map Wire.erase) _ = _
  rw [Wire.read,List.map_map,List.map_map]
  apply List.map_congr_left
  intro z _
  change (Wire.ask (data (pack q t w)) i.val z.1.val,z.2) = ((q i z.1).val,z.2)
  rw [ask_eq]

include h hf

theorem column_eq (e : Fin m) :
    atColumn (pack q t w) u e.val = vec σ (Neg.readings q f (FreeGroup.of e)) := by
  change products k (fun i => tag u (Wire.ask (data (pack q t w)) i e.val)) = _
  rw [products,Wire.range_map,vec]
  apply congrArg List.ofFn
  funext i
  change tag u (Wire.ask (data (pack q t w)) i.val e.val) =
    σ (f (FreeGroup.map (q i) (FreeGroup.of e)))
  rw [ask_eq,hf,h.inj.eq_iff,FreeGroup.map.of]

private theorem value_map (l : Letters n) :
    value b u (l.map Wire.erase) = σ (f (FreeGroup.mk l)) := by
  induction l with
  | nil =>
    change unit b = σ (f 1)
    rw [map_one,h.one]
  | cons z l ih =>
    change mul b (bif z.2 then tag u z.1.val else inv b (tag u z.1.val))
      (value b u (l.map Wire.erase)) = σ (f (FreeGroup.mk [z] * FreeGroup.mk l))
    rw [map_mul,h.product,ih]
    obtain ⟨i,s⟩ := z
    cases s
    · change mul b (inv b (tag u i.val)) _ = mul b (σ (f (FreeGroup.of i)⁻¹)) _
      rw [map_inv,h.inverse,hf]
    · change mul b (tag u i.val) _ = mul b (σ (f (FreeGroup.of i))) _
      rw [hf]

theorem word_eq :
    atWord (pack q t w) b u = vec σ (Neg.readings q f (FreeGroup.mk w)) := by
  change products k (fun i =>
    value b u (Wire.read (data (pack q t w)) (source (pack q t w)) i)) = _
  rw [products,Wire.range_map,vec]
  apply congrArg List.ofFn
  funext i
  change value b u (Wire.read (data (pack q t w)) (source (pack q t w)) i.val) =
    σ (f (FreeGroup.map (q i) (FreeGroup.mk w)))
  rw [read_eq,FreeGroup.map.mk]
  exact value_map h u f hf _

#print axioms assign
#print axioms column_eq
#print axioms word_eq
end XG.LiftRun.Book
