import AugK
import AugLabels

/-!
Les monômes ∏ (ℓᵢ−1) d'une base d'un groupe abélien libre engendrent
le gradué entier. Le raisonnement emploie la linéarité de la première
différence modulo les produits de deux différences.
-/

namespace XG.Aug
noncomputable section

variable {ι L Q M : Type} [CommGroup L] [Group Q] [AddCommGroup M]

theorem diff_expansion (x y : Q) :
    diff (x*y) = diff x + diff y + diff x * diff y := by
  rw [diff_eq, diff_eq, diff_eq, atom_mul, mul_sub, sub_mul, mul_one, one_mul]
  abel

def linDiff (F : ZR L →ₗ[ℤ] M) (h : ∀ l k : L, F (diff l * diff k) = 0) :
    Additive L →ₗ[ℤ] M :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x => F (diff x.toMul)
      map_zero' := by
        change F (diff (1 : L)) = 0
        rw [diff_one, map_zero]
      map_add' := by
        intro x y
        change F (diff (x.toMul*y.toMul)) = _
        rw [diff_expansion, map_add, h, add_zero, map_add] }

@[simp] theorem linDiff_apply (F : ZR L →ₗ[ℤ] M)
    (h : ∀ l k : L, F (diff l * diff k) = 0) (x : Additive L) :
    linDiff F h x = F (diff x.toMul) := rfl

variable (b : Module.Basis ι ℤ (Additive L))

def mono (s : Multiset ι) : ZR L :=
  (s.map (fun i => diff (b i).toMul)).prod

@[simp] theorem mono_zero : mono b 0 = 1 := by simp [mono]

theorem mono_cons (i : ι) (s : Multiset ι) :
    mono b (i ::ₘ s) = mono b s * diff (b i).toMul := by
  rw [mono, Multiset.map_cons, Multiset.prod_cons, mul_comm, mono]

theorem mono_mem (s : Multiset ι) : mono b s ∈ fil L s.card := by
  induction s using Multiset.induction_on with
  | empty => exact Submodule.mem_top
  | cons i s ih => rw [mono_cons, Multiset.card_cons]; exact fil_mul ih (diff_mem_fil _)

private theorem basis_diff_aux (x : ZR L) (S : Submodule ℤ (ZR L))
    (h2 : ∀ l k, x * (diff l * diff k) ∈ S)
    (hb : ∀ i, x * diff (b i).toMul ∈ S) (l : L) : x * diff l ∈ S := by
  let F : ZR L →ₗ[ℤ] (ZR L ⧸ S) := S.mkQ.comp (LinearMap.mulLeft ℤ x)
  have h : ∀ l k, F (diff l * diff k) = 0 := fun l k =>
    (Submodule.Quotient.mk_eq_zero S).mpr (h2 l k)
  have fz : linDiff F h = 0 := b.ext (fun i =>
    (Submodule.Quotient.mk_eq_zero S).mpr (hb i))
  have ev := DFunLike.congr_fun fz (Additive.ofMul l)
  exact (Submodule.Quotient.mk_eq_zero S).mp ev

theorem mono_generate (a : ℕ) (S : Submodule ℤ (ZR L))
    (hs : fil L (a+1) ≤ S) (hm : ∀ s : Multiset ι, s.card = a → mono b s ∈ S) :
    fil L a ≤ S := by
  induction a generalizing S with
  | zero =>
    intro x _
    refine atom_induction (C := fun z => z ∈ S) x S.zero_mem
      (fun _ _ => S.add_mem) (fun c _ => S.smul_mem c) ?_
    intro l
    have hu := hm 0 rfl
    rw [mono_zero] at hu
    simpa only [diff_eq, sub_add_cancel] using S.add_mem (hs (diff_mem_fil l)) hu
  | succ a ih =>
    intro x hx
    refine fil_succ_induction (C := fun z => z ∈ S) hx S.zero_mem
      (fun _ _ => S.add_mem) (fun c _ => S.smul_mem c) ?_
    intro y hy l
    let B := S.comap (LinearMap.mulRight ℤ (diff l))
    have hb : fil L (a+1) ≤ B := fun _ hz => hs (fil_mul hz (diff_mem_fil l))
    have he : ∀ s : Multiset ι, s.card = a → mono b s ∈ B := by
      intro s hsa
      change mono b s * diff l ∈ S
      refine basis_diff_aux b _ _ ?_ ?_ l
      · intro w z
        have hsm := mono_mem b s
        rw [hsa] at hsm
        exact hs (fil_mul (m := a) (n := 2) hsm (fil_mul (diff_mem_fil w) (diff_mem_fil z)))
      · intro i
        rw [← mono_cons]
        exact hm _ (by rw [Multiset.card_cons, hsa])
    exact ih B hb he hy

abbrev Tags (ι : Type) (a : ℕ) := {s : Multiset ι // s.card = a}

def elMono {a : ℕ} (s : Tags ι a) : fil L a :=
  ⟨mono b s, by have h := mono_mem b s; rw [s.property] at h; exact h⟩

def clsMono {a : ℕ} (s : Tags ι a) : T L a :=
  proj _ _ (elMono b s)

theorem mono_spanning (a : ℕ) :
    ⊤ ≤ Submodule.span ℤ (Set.range (clsMono (a := a) b)) := by
  let C := Submodule.span ℤ (Set.range (clsMono (a := a) b))
  let S := (C.comap (proj (fil L a) (fil L (a+1)))).map (fil L a).subtype
  have hs : fil L (a+1) ≤ S := by
    intro x hx
    let y : fil L a := ⟨x, fil_anti (Nat.le_succ _) hx⟩
    refine ⟨y, ?_, rfl⟩
    change proj (fil L a) (fil L (a+1)) y ∈ C
    rw [(proj_zero y).mpr hx]
    exact C.zero_mem
  have hm : ∀ s : Multiset ι, s.card = a → mono b s ∈ S := by
    intro s hsa
    exact ⟨elMono b ⟨s, hsa⟩, Submodule.mem_comap.mpr
      (Submodule.subset_span ⟨⟨s, hsa⟩, rfl⟩), rfl⟩
  intro t _
  obtain ⟨x, rfl⟩ := proj_surj _ _ t
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (mono_generate b a S hs hm x.property)
  have he' : y = x := Subtype.ext he
  rw [← he']
  exact hy

end
end XG.Aug
