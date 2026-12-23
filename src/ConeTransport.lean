import ConePassage
import ConeFill

/-! Transport du remplissage d'un représentant profond jusqu'au bord exact,
puis ajout simultané de tous les simplexes de taille r. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} [NeZero k] {q : Table k m n} {U V S : Finset (Fin k)} {r b h : ℕ}
variable {v : Vertices k m} {σ : Board q} {P : Movie q}

/-- Les boîtes sont orientées du temps un vers le temps zéro. -/
theorem Passage.transport (p : Passage S b v σ P) (hb : h ≤ b)
    {z : G q (Fin k)} (hz : z ∈ level q S (Fin k) h)
    (ez : ∀ U, Face S U → Agree (Over U) z (endpoint P U)) :
    ∃ y ∈ level q S (Fin k) h, ∀ U, Face S U →
      Agree (Over U) y (centered v (anchor S) (σ U)) := by
  classical
  let I := Finset.univ.filter (Face S)
  have hi (U) : U ∈ I ↔ Face S U := by simp [I]
  let a := extendTime q z
  have ba : a ∈ level q S (Fin k × Bool) h := pull_level _ hz
  have base (U) (e : U ∈ I) :
      Agree (fun w : Fin k × Bool => Box U w ∧ w.2 = true) (P U) a := by
    intro Y _ f hf
    let g : Y → Fin k := Prod.fst ∘ f
    have fg : (fun i => (i,true)) ∘ g = f := by
      funext y
      exact Prod.ext rfl (hf y).2.symm
    have ep := (ez U ((hi _).mp e)).symm g (fun y => (hf y).1)
    unfold endpoint sectionAt at ep
    rw [pull_comp, fg] at ep
    exact ep.trans (pull_comp q f Prod.fst z).symm
  let flip (w : Fin k × Bool) := (w.1,!w.2)
  obtain ⟨y,hy,_,hY⟩ := boxes_split I Box (fun w : Fin k × Bool => w.2 = true) a P
    ba (fun U e => level_anti hb (p.lv U ((hi _).mp e))) base
    (fun U e V f => p.coh.pair (fun _ _ h n s => h.down n s) ((hi U).mp e) ((hi V).mp f))
    flip flip (by funext w; simp [flip])
    (by intro w hw; simp [flip,hw]) (by intro w hw; simp [flip,hw])
    Over (fun _ _ _ e => e) (fun _ _ _ e => e)
  exact ⟨sectionAt q false y,pull_level _ hy,fun U e =>
    ((hY U ((hi U).mpr e)).sectionAt false).trans (p.low U e)⟩

def FillFace (S : Finset (Fin k)) (h : ℕ) (σ : Board q) : Prop :=
  ∃ x ∈ level q S (Fin k) h, ∀ U, Face S U → Agree (Over U) (σ U) x

theorem Passage.attach (p : Passage S b v σ P) (sk : Skeleton r b v σ)
    (fill : FillK q) (hs : 3 ≤ S.card) (hh : 2 ≤ h)
    (hb : coneQ (S.card-2) h ≤ b)
    (de : ∀ U, Face S U → endpoint P U ∈ rel q S S (Fin k) b) :
    FillFace S h σ := by
  have d := Nat.le_trans (coneQ_ge _ _) hb
  obtain ⟨z,hz,ez⟩ := fill S hs h hh (endpoint P) p.endpoint_coh
    (fun U hu => rel_anti hb (de U hu))
  have hz' : z ∈ level q S (Fin k) h := ⟨A_axis (rel_A hz),rel_delta hz⟩
  obtain ⟨y,hy,ey⟩ := p.transport d hz' ez
  let c := const q (Fin k) (v (anchor S))
  have hc : c ∈ level q S (Fin k) h :=
    ⟨const_axis q _ _ _,delta_map _ (delta_anti d (sk.deep _))⟩
  refine ⟨y * c,Subgroup.mul_mem _ hy hc,?_⟩
  intro U hu
  have e := (ey U hu).mul (Agree.refl c)
  unfold centered at e
  rw [show const q (Fin k) (v (anchor S)) = c from rfl,inv_mul_cancel_right] at e
  exact e.symm

omit [NeZero k] in
theorem Skeleton.attach (sk : Skeleton r b v σ) (hr : 3 ≤ r) (d : h ≤ b)
    (fill : ∀ S : Finset (Fin k), S.card = r → FillFace S h σ) :
    ∃ τ : Board q, Skeleton (r+1) h v τ := by
  classical
  let τ (U : Finset (Fin k)) := if e : U.card = r then (fill U e).choose else σ U
  have old {U} (hu : U.card < r) : τ U = σ U := by simp [τ,hu.ne]
  have new {U} (e : U.card = r) :
      τ U ∈ level q U (Fin k) h ∧ ∀ V, Face U V → Agree (Over V) (σ V) (τ U) := by
    unfold τ
    rw [dite_eq_left e]
    exact (fill _ e).choose_spec
  have coh : Coherent id (Small (r+1)) τ := by
    intro U V hu hv sub
    have hc := Finset.card_le_card sub
    have vc := hv.2
    by_cases e : V.card ≤ U.card
    · rw [Finset.eq_of_subset_of_card_le sub e]
      exact Agree.refl _
    rw [old (U := U) (by omega)]
    by_cases eq : V.card = r
    · exact (new eq).2 U ⟨hu.1,sub,by omega⟩
    rw [old (U := V) (by omega)]
    exact sk.coh ⟨hu.1,by omega⟩ ⟨hv.1,by omega⟩ sub
  refine ⟨τ,fun i => delta_anti d (sk.deep i),?_,coh,?_⟩
  · intro U hu
    by_cases e : U.card = r
    · exact (new e).1
    have hc := hu.2
    rw [old (by omega)]
    exact level_anti d (sk.lv U ⟨hu.1,by omega⟩)
  · intro U hu i hi
    have hs : Small (r+1) {i} := ⟨Finset.singleton_nonempty _,by rw [Finset.card_singleton]; omega⟩
    have hc : ({i} : Finset (Fin k)).card < r := by rw [Finset.card_singleton]; omega
    rw [← (coh hs hu (Finset.singleton_subset_iff.mpr hi)).at_point
      (x := i) (Finset.mem_singleton_self _),old hc]
    exact sk.atV _ ⟨hs.1,hc⟩ i (Finset.mem_singleton_self _)

end
end XG.Grid
