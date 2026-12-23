import AugN2

/-!
Les formules sont indépendantes des bases et des sections choisies dans
chaque degré. Les trois flèches commutent à tout morphisme de suites.
-/

namespace XG.Aug
noncomputable section
open scoped TensorProduct

variable {L Q P L' Q' P' : Type} [CommGroup L] [Group Q] [Group P]
  [CommGroup L'] [Group Q'] [Group P']
  {j : L →* Q} {π : Q →* P} {j' : L' →* Q'} {π' : Q' →* P'}
  {f : L →* L'} {g : Q →* Q'} {k : P →* P'}

structure Square (j : L →* Q) (π : Q →* P) (j' : L' →* Q') (π' : Q' →* P')
    (f : L →* L') (g : Q →* Q') (k : P →* P') : Prop where
  left : g.comp j = j'.comp f
  right : k.comp π = π'.comp g

namespace Square

variable (s : Square j π j' π' f g k)

include s in
theorem r_comm (z : ZR Q) : rmap k (rmap π z) = rmap π' (rmap g z) := by
  rw [rmap_comp_apply, s.right, ← rmap_comp_apply]

include s in
theorem l_comm (x : ZR L) : rmap g (rmap j x) = rmap j' (rmap f x) := by
  rw [rmap_comp_apply, s.left, ← rmap_comp_apply]

include s in
theorem k_mem {a : ℕ} {z : ZR Q} (hz : z ∈ Kpow j a) :
    rmap g z ∈ Kpow j' a := kmap f g s.left hz

include s in
theorem kTr_mem {a m : ℕ} {z : ZR Q} (hz : z ∈ Kpow j a ⊔ fil Q m) :
    rmap g z ∈ Kpow j' a ⊔ fil Q' m := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_, s.k_mem hx, _, fil_map g hy, rfl⟩

include s in
theorem inside_mem {a m : ℕ} {z : ZR Q} (hz : z ∈ inside j a m) :
    rmap g z ∈ inside j' a m := ⟨s.k_mem hz.1, fil_map g hz.2⟩

def first (s : Square j π j' π' f g k) (a : ℕ) : First j a →ₗ[ℤ] First j' a :=
  sliceMap (rmap g).toLinearMap (fun _ hz => s.k_mem hz) (fun _ hz => s.k_mem hz)

def firstTr (s : Square j π j' π' f g k) (a m : ℕ) :
    FirstTr j a m →ₗ[ℤ] FirstTr j' a m :=
  sliceMap (rmap g).toLinearMap (fun _ hz => s.kTr_mem hz) (fun _ hz => s.kTr_mem hz)

def second (s : Square j π j' π' f g k) (a m : ℕ) :
    Second j a m →ₗ[ℤ] Second j' a m :=
  sliceMap (rmap g).toLinearMap (fun _ hz => s.inside_mem hz) (fun _ hz => s.inside_mem hz)

end Square

section General

variable {Y V Y' V' : Type} [AddCommGroup Y] [AddCommGroup Y']
  [AddCommGroup V] [AddCommGroup V'] {a : ℕ}
  {A B : Submodule ℤ (ZR Q)} {A' B' : Submodule ℤ (ZR Q')}
  {p : Y →ₗ[ℤ] V} {u : Y →ₗ[ℤ] ZR Q} {p' : Y' →ₗ[ℤ] V'} {u' : Y' →ₗ[ℤ] ZR Q'}
  [Module.Free ℤ (T L a)] [Module.Free ℤ V]
  [Module.Free ℤ (T L' a)] [Module.Free ℤ V']

theorem Pairing.natural (H : Pairing j a A B p u) (H' : Pairing j' a A' B' p' u')
    (f : L →* L') (g : Q →* Q') (l : V →ₗ[ℤ] V') (hs : g.comp j = j'.comp f)
    (ha : ∀ z ∈ A, rmap g z ∈ A') (hb : ∀ z ∈ B, rmap g z ∈ B')
    (hy : ∀ y, ∃ y', u' y' = rmap g (u y) ∧ l (p y) = p' y')
    (w : T L a ⊗[ℤ] V) :
    sliceMap (rmap g).toLinearMap ha hb (H.mult w) =
      H'.mult (TensorProduct.map (tMap f a) l w) := by
  refine H.induction (C := fun w =>
    sliceMap (rmap g).toLinearMap ha hb (H.mult w) =
      H'.mult (TensorProduct.map (tMap f a) l w)) w ?_ ?_
  · intro x y
    obtain ⟨y', hu, hp⟩ := hy y
    erw [Pairing.mult_tmul, sliceMap_proj, TensorProduct.map_tmul, tMap_proj, hp,
      Pairing.mult_tmul]
    apply congrArg (proj _ _)
    apply Subtype.ext
    change rmap g (u y * rmap j x) = u' y' * rmap j' (rmap f x)
    rw [map_mul, hu, rmap_comp_apply, hs, ← rmap_comp_apply]
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]

end General

attribute [local instance] freeT free_submodule

variable [Module.Free ℤ (Additive L)] [Module.Free ℤ (Additive L')]
  {c : ℕ} (e : Exact j π) (e' : Exact j' π') (h : Depth j c) (h' : Depth j' c)
  (s : Square j π j' π' f g k)

theorem n1_natural (a : ℕ) (w : T L a ⊗[ℤ] ZR P) :
    s.first a (n1 e h a w) =
      n1 e' h' a (TensorProduct.map (tMap f a) (rmap k).toLinearMap w) :=
  (e.line a).natural (e'.line a) f g (rmap k).toLinearMap s.left
    (fun _ hz => s.k_mem hz) (fun _ hz => s.k_mem hz)
    (fun z => ⟨rmap g z, rfl, s.r_comm z⟩) w

variable {r : ℕ} [Module.Free ℤ (Tr P r)] [Module.Free ℤ (Tr P' r)]

theorem n1tr_natural (a : ℕ) (hr : 0 < r) (w : T L a ⊗[ℤ] Tr P r) :
    s.firstTr a (c*a+r) (n1tr e h a hr w) =
      n1tr e' h' a hr (TensorProduct.map (tMap f a) (trMap k r) w) :=
  (e.trunc h a r).natural (e'.trunc h' a r) f g (trMap k r) s.left
    (fun _ hz => s.kTr_mem hz) (fun _ hz => s.kTr_mem hz)
    (fun z => ⟨rmap g z, rfl, congrArg (fil P' r).mkQ (s.r_comm z)⟩) w

theorem n2_natural (a : ℕ) (hr : 0 < r) (w : T L a ⊗[ℤ] fil P r) :
    s.second a (c*a+r) (n2 e h a hr w) =
      n2 e' h' a hr (TensorProduct.map (tMap f a) (linFil k r) w) :=
  (e.second h a r).natural (e'.second h' a r) f g (linFil k r) s.left
    (fun _ hz => s.inside_mem hz) (fun _ hz => s.inside_mem hz)
    (fun z => ⟨linFil g r z, rfl, Subtype.ext (s.r_comm z)⟩) w

end
end XG.Aug
