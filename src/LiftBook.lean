import LiftBookGroup
import LiftBookWords
import LiftBookExact
import LiftClosure

/-! Equivalence of the primitive, list-based finite certificate and
failure of unpromised lifting. -/
namespace XG.LiftRun.Book
variable {k m n : ℕ} (q : Table k m n) (t : ℕ) (w : Letters m)

theorem sound (ht : 2 ≤ t) (y : Booklet) (h : Test (pack q t w) y) :
    ¬ ∃ v, Solves q t w v := by
  obtain ⟨b,u,c⟩ := y
  obtain ⟨hl,hu,hc,hg,hz⟩ := h
  obtain ⟨G,g,F,σ,hr⟩ := assemble b hl
  obtain ⟨f,hf⟩ := assign hr n u hu
  let T := Neg.readings q f
  have he (e : Fin m) : draw σ (T (FreeGroup.of e)) ∈ line c 0 := by
    have H := hg e.val e.isLt
    rw [column_eq hr q t w u f hf e] at H
    exact H
  refine (no_lift q t w ht).mpr ⟨G,g,F,f,?_⟩
  intro v hv eq
  change series b k t c at hc
  have ha := includes (t := t) hr c hc (by omega) T he v hv
  have hx : T v = T (FreeGroup.mk w) := funext eq
  rw [hx] at ha
  apply hz
  rw [word_eq hr q t w u f hf]
  exact ha

theorem complete (ht : 2 ≤ t) (hn : ¬ ∃ v, Solves q t w v) :
    ∃ y : Booklet, Test (pack q t w) y := by
  obtain ⟨G,g,F,f,hf⟩ := (no_lift q t w ht).mp hn
  obtain ⟨b,σ,hl,hr⟩ := encode G
  let T := Neg.readings q f
  let u := draw σ (fun i => f (FreeGroup.of i))
  have hu (i : Fin n) : tag u i.val = σ (f (FreeGroup.of i)) :=
    tag_draw σ (fun i => f (FreeGroup.of i)) i
  have ht' : 0 < t := by omega
  obtain ⟨c,hc,he⟩ := exact_chain hr ht' T.range
  refine ⟨(b,u,c),hl,?_,hc,?_,?_⟩
  · intro j hj
    rw [hu ⟨j,hj⟩]
    apply hr.lt
  · intro e he'
    let j : Fin m := ⟨e,he'⟩
    rw [column_eq hr q t w u f hu j]
    exact (he 0 ht' _).mpr ⟨_,rfl⟩
  · rw [word_eq hr q t w u f hu]
    intro he'
    have hm := (he (t-1) (by omega) (T (FreeGroup.mk w))).mp he'
    rw [← Subgroup.map_top T,← Subgroup.map_lowerCentralSeries] at hm
    obtain ⟨v,hv,hv'⟩ := hm
    exact hf v hv (congrFun hv')

theorem alternatives (ht : 2 ≤ t) :
    (¬ ∃ v, Solves q t w v) ↔ ∃ y : Booklet, Test (pack q t w) y :=
  ⟨complete q t w ht,fun ⟨y,h⟩ => sound q t w ht y h⟩

theorem on_raw (a : Raw) (ha : OK a) : (¬ Has a) ↔ ∃ y, Test a y := by
  let p := Wire.table (data a) ha.2.1
  let u := typed a ha.2.2
  have H := alternatives p (target a) u ha.1
  rw [← has_pack _ _ _ ha.1] at H
  have e : pack p (target a) u = a := pack_table a ha
  rwa [e] at H

#print axioms alternatives
#print axioms on_raw
end XG.LiftRun.Book
