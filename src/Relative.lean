import JetAction
/-! Relative dimension filtrations. Normality is needed only inside the
subgroup on a prescribed set of axes. -/
namespace XG.Col
noncomputable section
open XG.Aug
variable {G : Type} [Group G]

def bracket (p x : G) := p*x*p⁻¹*x⁻¹

@[simp] theorem bracket_one (p : G) : bracket p 1 = 1 := by simp [bracket]
@[simp] theorem one_bracket (p : G) : bracket 1 p = 1 := by simp [bracket]

theorem bracket_delta {n : ℕ} (p : G) {x : G} (hx : x ∈ delta G n) :
    bracket p x ∈ delta G (n+1) := by
  have a : diff p * diff x ∈ fil G (n+1) := by
    rw [Nat.add_comm n]
    exact fil_mul (diff_mem_fil p) (mem_delta.mp hx)
  have b : diff x * diff p ∈ fil G (n+1) :=
    fil_mul (mem_delta.mp hx) (diff_mem_fil p)
  have eq : diff (bracket p x) =
      (diff p * diff x - diff x * diff p) * atom p⁻¹ * atom x⁻¹ := by
    rw [show diff p * diff x - diff x * diff p = atom (p*x) - atom (x*p) by
      rw [atom_mul,atom_mul,Aug.diff_eq,Aug.diff_eq]; noncomm_ring]
    simp only [sub_mul,← atom_mul,mul_inv_cancel_right,mul_inv_cancel,atom_one,bracket,Aug.diff_eq]
  rw [mem_delta,eq]
  exact fil_right (fil_right (Submodule.sub_mem _ a b) _) _

def Stable (A K : Subgroup G) : Prop :=
  ∀ {p x : G}, p ∈ A → x ∈ K → p*x*p⁻¹ ∈ K

structure Tower (G : Type) [Group G] where
  level : ℕ → Subgroup G
  ambient : ∀ i, level i ≤ level 0
  stable : ∀ i, Stable (level 0) (level i)
  raise : ∀ i, ∀ {p x}, p ∈ level 1 → x ∈ level i → bracket p x ∈ level (i+1)

namespace Tower
theorem absolute_zero : delta G 0 = ⊤ := by
  ext x
  simp [mem_delta]

def absolute (G : Type) [Group G] : Tower G where
  level := delta G
  ambient _ := delta_anti (Nat.zero_le _)
  stable _ {_ _} _ hx := Subgroup.Normal.conj_mem inferInstance _ hx _
  raise _ {_ _} _ hx := bracket_delta _ hx

variable (A K : Subgroup G)

def layer : ℕ → Subgroup G
  | 0 => A
  | n+1 => (delta K (n+1)).map K.subtype

@[simp] theorem layer_one : layer A K 1 = K := by
  ext x
  constructor
  · rintro ⟨y,_,rfl⟩; exact y.property
  · intro hx; exact ⟨⟨x,hx⟩,diff_mem_fil _,rfl⟩

theorem layer_stable (h : Stable A K) (n : ℕ) : Stable A (layer A K n) := by
  intro p x hp hx
  cases n with
  | zero => exact A.mul_mem (A.mul_mem hp hx) (A.inv_mem hp)
  | succ n =>
    obtain ⟨y, hy,rfl⟩ := hx
    let f : K →* K := ((MulAut.conj p).toMonoidHom.comp K.subtype).codRestrict K
      (fun z => h hp z.property)
    exact ⟨f y,delta_map f hy,rfl⟩

def relative (le : K ≤ A) (h : Stable A K) : Tower G where
  level := layer A K
  ambient n := by
    cases n with
    | zero => exact le_rfl
    | succ n => rintro x ⟨y,_,rfl⟩; exact le y.property
  stable := layer_stable A K h
  raise i := by
    rw [layer_one]
    intro p x hp hx
    cases i with
    | zero =>
      rw [layer_one]
      rw [bracket, mul_assoc p x, mul_assoc p]
      exact K.mul_mem hp (h hx (K.inv_mem hp))
    | succ n =>
      obtain ⟨y,hy,rfl⟩ := hx
      exact ⟨bracket (⟨p,hp⟩ : K) y, bracket_delta _ hy,rfl⟩

def discrete (G : Type) [Group G] : Tower G :=
  relative ⊤ ⊥ bot_le (by intro p x _ hx; simp_all)

theorem discrete_one {x : G} (h : x ∈ (discrete G).level 1) : x = 1 := by
  change x ∈ layer ⊤ (⊥ : Subgroup G) 1 at h
  simpa using h

end Tower
end
end XG.Col
