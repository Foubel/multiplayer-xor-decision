import ChainHomotopy

/-!
Subobjects, a connected path object, and the associated dimension shift.
-/

namespace XG.Chain
noncomputable section

/-- Restrict a linear map whenever an index condition holds. Values
outside the simplicial range are irrelevant and are set to zero. -/
def restr {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (U : Submodule ℤ M) (V : Submodule ℤ N) (f : M →ₗ[ℤ] N)
    (P : Prop) [Decidable P] (h : P → ∀ x ∈ U, f x ∈ V) : U →ₗ[ℤ] V :=
  if hp : P then (f.comp U.subtype).codRestrict V (fun x => h hp _ x.property) else 0

lemma restr_apply {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {U : Submodule ℤ M} {V : Submodule ℤ N} {f : M →ₗ[ℤ] N}
    {P : Prop} [Decidable P] {h : P → ∀ x ∈ U, f x ∈ V} (hp : P) (x : U) :
    (restr U V f P h x : N) = f x := by
  simp [restr, hp]

namespace Sim

variable {A B C : Sim}

section Sub

variable (A : Sim) (U : A.Parts)
  (hd : ∀ n i, i ≤ n+1 → ∀ x ∈ U (n+1), A.d n i x ∈ U n)
  (hs : ∀ n i, i ≤ n → ∀ x ∈ U n, A.s n i x ∈ U (n+1))

/-- Degreewise restriction of a simplicial abelian group. -/
def sub : Sim where
  X n := U n
  d n i := restr (U _) (U _) (A.d n i) (i ≤ n+1) (hd n i)
  s n i := restr (U _) (U _) (A.s n i) (i ≤ n) (hs n i)
  dd n i j hij hj x := by
    apply Subtype.ext
    rw [restr_apply (show i ≤ n+1 by omega), restr_apply (show j+1 ≤ n+1+1 by omega),
        restr_apply hj, restr_apply (show i ≤ n+1+1 by omega), A.dd _ _ _ hij hj]
  id0 n i hi x := by
    apply Subtype.ext
    rw [restr_apply (show i ≤ n+1 by omega), restr_apply hi, A.id0 _ _ hi]
  id1 n i hi x := by
    apply Subtype.ext
    rw [restr_apply (show i+1 ≤ n+1 by omega), restr_apply hi, A.id1 _ _ hi]
  lt n i j hij hj x := by
    apply Subtype.ext
    rw [restr_apply (show i ≤ n+1+1 by omega), restr_apply hj,
        restr_apply (show j-1 ≤ n by omega), restr_apply (show i ≤ n+1 by omega),
        A.lt _ _ _ hij hj]
  gt n i j hji hi x := by
    apply Subtype.ext
    rw [restr_apply (show i+1 ≤ n+1+1 by omega), restr_apply (show j ≤ n+1 by omega),
        restr_apply (show j ≤ n by omega), restr_apply hi, A.gt _ _ _ hji hi]

def subInc : Map (A.sub U hd hs) A where
  app n := (U n).subtype
  nat n i hi x := (restr_apply (h := hd n i) hi x).symm
  deg n i hi x := (restr_apply (h := hs n i) hi x).symm

lemma sub_free (h : A.IsFree) : (A.sub U hd hs).IsFree := by
  intro n
  have := h n
  exact free_of_injective (U n).subtype (U n).subtype_injective

end Sub

namespace Map

variable (f : Map A B)

def comp (g : Map B C) (f : Map A B) : Map A C where
  toHom := g.toHom.comp f.toHom
  deg n i hi x := by simp only [Hom.comp, LinearMap.comp_apply, g.deg n i hi, f.deg n i hi]

lemma ker_d (n i : ℕ) (hi : i ≤ n+1) (x : A.X (n+1)) (hx : x ∈ LinearMap.ker (f.app _)) :
    A.d n i x ∈ LinearMap.ker (f.app _) := by
  rw [LinearMap.mem_ker, ← f.nat _ _ hi, LinearMap.mem_ker.mp hx, map_zero]

lemma ker_s (n i : ℕ) (hi : i ≤ n) (x : A.X n) (hx : x ∈ LinearMap.ker (f.app _)) :
    A.s n i x ∈ LinearMap.ker (f.app _) := by
  rw [LinearMap.mem_ker, ← f.deg _ _ hi, LinearMap.mem_ker.mp hx, map_zero]

def ker : Sim := A.sub (fun n => LinearMap.ker (f.app n)) f.ker_d f.ker_s
def inc : Map f.ker A :=
  A.subInc (fun n => LinearMap.ker (f.app n)) f.ker_d f.ker_s

lemma short (hs : ∀ n, Function.Surjective (f.app n)) :
    Short f.inc.toHom f.toHom where
  inj _ := Subtype.val_injective
  surj := hs
  ker _ x := ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

lemma free (h : A.IsFree) : f.ker.IsFree :=
  A.sub_free _ _ _ h

end Map

/-- The constant simplicial group. -/
def constant (M : Type) [AddCommGroup M] : Sim where
  X _ := M
  d _ _ := LinearMap.id
  s _ _ := LinearMap.id
  dd _ _ _ _ _ _ := rfl
  id0 _ _ _ _ := rfl
  id1 _ _ _ _ := rfl
  lt _ _ _ _ _ _ := rfl
  gt _ _ _ _ _ _ := rfl

variable (A : Sim)

/-- Upper décalage. -/
def shift : Sim where
  X n := A.X (n+1)
  d n := A.d (n+1)
  s n := A.s (n+1)
  dd n i j hi hj := A.dd (n+1) i j hi (by omega)
  id0 n i hi := A.id0 (n+1) i (by omega)
  id1 n i hi := A.id1 (n+1) i (by omega)
  lt n i j hi hj := A.lt (n+1) i j hi (by omega)
  gt n i j hj hi := A.gt (n+1) i j hj (by omega)

def vertex : ∀ n, A.X n →ₗ[ℤ] A.X 0
  | 0 => LinearMap.id
  | n+1 => (vertex n).comp (A.d n 0)

lemma vertex_d (n i : ℕ) (hi : i ≤ n) (x : A.X (n+1)) :
    A.vertex n (A.d n i x) = A.vertex (n+1) x := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change A.vertex n (A.d n 0 (A.d (n+1) (i+1) x)) =
        A.vertex (n+1) (A.d (n+1) 0 x)
      rw [A.dd n 0 i (by omega) (by omega), ih i (by omega)]

lemma vertex_s (n i : ℕ) (hi : i ≤ n) (x : A.X n) :
    A.vertex (n+1) (A.s n i x) = A.vertex n x := by
  rw [← A.vertex_d n i hi, A.id0 n i hi]

def endpoint : Map A.shift (constant (A.X 0)) where
  app n := A.vertex (n+1)
  nat n i hi x := (A.vertex_d (n+1) i hi x).symm
  deg n i hi x := (A.vertex_s (n+1) i (by omega) x).symm

/-- Paths whose last vertex is zero. -/
def path : Sim := A.endpoint.ker

def drop : Map A.shift A where
  app n := A.d n (n+1)
  nat n i hi x := A.dd n i (n+1) hi (by omega) x
  deg n i hi x := (A.gt n (n+1) i (by omega) (by omega) x).symm

def start : Map A.path A := A.drop.comp A.endpoint.inc

def loops : Sim := A.start.ker

/-- Connectedness as an edge-lifting property. -/
lemma edge (h : A.ExactAt 0) (v : A.X 0) : ∃ e, A.d 0 0 e = v ∧ A.d 0 1 e = 0 := by
  obtain ⟨e, he⟩ := h v trivial
  rw [bd_zero] at he
  refine ⟨e - A.s 0 0 (A.d 0 1 e), ?_, ?_⟩
  · rw [map_sub, A.id0 0 0 (by omega), he]
  · rw [map_sub, A.id1 0 0 (by omega), sub_self]

lemma cap (h : A.ExactAt 0) (v : A.X 0) (n : ℕ) :
    ∃ e, A.vertex (n+1) e = v ∧ A.d n (n+1) e = 0 := by
  induction n with
  | zero => exact A.edge h v
  | succ n ih =>
    obtain ⟨e, hv, he⟩ := ih
    refine ⟨A.s (n+1) 0 e, ?_, ?_⟩
    · rw [A.vertex_s _ _ (by omega), hv]
    · rw [A.gt n (n+1) 0 (by omega) (by omega), he, map_zero]

lemma start_surj (h : A.ExactAt 0) (n : ℕ) : Function.Surjective (A.start.app n) := by
  intro x
  obtain ⟨e, hv, he⟩ := A.cap h (A.vertex n x) n
  have hh : A.vertex (n+1) (A.s n n x - e) = 0 := by
    rw [map_sub, A.vertex_s _ _ (by omega), hv, sub_self]
  refine ⟨⟨A.s n n x - e, hh⟩, ?_⟩
  change A.d n (n+1) (A.s n n x - e) = x
  rw [map_sub, A.id1 _ _ (by omega), he, sub_zero]

def pathT (n : ℕ) : A.path.X n →ₗ[ℤ] A.path.X (n+1) :=
  ((A.s (n+1) (n+1)).comp (A.endpoint.inc.app n)).codRestrict
    (LinearMap.ker (A.endpoint.app (n+1))) (by
      intro x
      change A.vertex (n+2) (A.s (n+1) (n+1) x.val) = 0
      exact (A.vertex_s (n+1) (n+1) (by omega) x.val).trans x.property)

def pathExtra : Extra A.path where
  t := A.pathT
  last n x := by
    apply Subtype.ext
    apply Eq.trans (A.endpoint.inc.nat n (n+1) (by omega) (A.pathT n x)).symm
    exact A.id0 (n+1) (n+1) (by omega) x.val
  face n i hi x := by
    apply Subtype.ext
    apply Eq.trans (A.endpoint.inc.nat (n+1) i (by omega) (A.pathT (n+1) x)).symm
    change A.d (n+2) i (A.s (n+2) (n+2) x.val) =
      A.s (n+1) (n+1) (A.endpoint.inc.app n (A.path.d n i x))
    erw [A.lt (n+1) i (n+2) (by omega) (by omega), ← A.endpoint.inc.nat _ _ hi]
    rfl
  zero x := by
    apply Subtype.ext
    apply Eq.trans (A.endpoint.inc.nat 0 0 (by omega) (A.pathT 0 x)).symm
    change A.d 1 0 (A.s 1 1 x.val) = 0
    have hx : A.d 0 0 x.val = 0 := x.property
    erw [A.lt 0 0 1 (by omega) (by omega), hx, map_zero]

lemma path_free (h : A.IsFree) : A.path.IsFree :=
  A.endpoint.free (fun n => h (n+1))

lemma loops_free (h : A.IsFree) : A.loops.IsFree :=
  A.start.free (A.path_free h)

lemma loops_vanish {a : ℕ} (h : A.Vanish (a+1)) : A.loops.Vanish a := by
  intro n hn
  exact (A.start.short (A.start_surj (h 0 (by omega)))).left
    (A.pathExtra.exactAt n) (h (n+1) (by omega))

end Sim
end
end XG.Chain
