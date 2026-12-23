import ColorOperation

/-! First-order action of an expression in a free kernel. The discrepancy
between a prescribed lift and the section contributes only in order two. -/
namespace XG.Col
noncomputable section
open XG.Aug
variable {W I G Z : Type} [Group W] [Group G] [Group Z] {N : I → Subgroup W}

def First (ι : Z →* G) (f : ZR W →ₗ[ℤ] ZR Z) (x : G) (a : ZR W) : Prop :=
  ∃ y : Z, ι y = x ∧ diff y - f a ∈ fil Z 2

variable {ι : Z →* G} {f : ZR W →ₗ[ℤ] ZR Z} {x y : G} {a b : ZR W}

theorem first_mul (u v : Z) : diff (u*v) - (diff u + diff v) ∈ fil Z 2 := by
  rw [show diff (u*v) - (diff u + diff v) = diff u * diff v by
    simp only [Aug.diff_eq,atom_mul]; noncomm_ring]
  exact fil_mul (m := 1) (n := 1) (diff_mem_fil u) (diff_mem_fil v)

theorem First.zero (ι : Z →* G) (f : ZR W →ₗ[ℤ] ZR Z) : First ι f 1 0 :=
  ⟨1,map_one _,by simp⟩

theorem First.add (h : First ι f x a) (k : First ι f y b) : First ι f (x*y) (a+b) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := k
  refine ⟨u*v,map_mul _ _ _,?_⟩
  rw [map_add,show diff (u*v) - (f a + f b) =
      (diff (u*v) - (diff u + diff v)) + ((diff u - f a) + (diff v - f b)) by abel]
  exact Submodule.add_mem _ (first_mul u v) (Submodule.add_mem _ hu hv)

theorem First.neg (h : First ι f x a) : First ι f x⁻¹ (-a) := by
  obtain ⟨u,rfl,hu⟩ := h
  refine ⟨u⁻¹,map_inv _ _,?_⟩
  have e := first_mul u⁻¹ u
  rw [inv_mul_cancel,diff_one,zero_sub] at e
  rw [map_neg,show diff u⁻¹ - - f a = -( -(diff u⁻¹ + diff u)) - (diff u - f a) by abel]
  exact Submodule.sub_mem _ (Submodule.neg_mem _ e) hu

omit [Group W] in
theorem First.inner (h : First ι f x a) (u : Z) :
    First ι f (ι u*x*(ι u)⁻¹) a := by
  obtain ⟨v,rfl,hv⟩ := h
  refine ⟨u*v*u⁻¹,by rw [map_mul,map_mul,map_inv],?_⟩
  have e := first_mul u u⁻¹
  rw [mul_inv_cancel,diff_one,zero_sub] at e
  have t := Submodule.add_mem (fil Z 2) (Submodule.add_mem _ (first_mul (u*v) u⁻¹) (first_mul u v))
    (Submodule.sub_mem _ hv e)
  convert t using 1
  abel

variable {r : W → G} {p : Mark N → G}

def Acts (ι : Z →* G) (f : ZR W →ₗ[ℤ] ZR Z) (r : W → G) : Prop :=
  ∀ (w : W) {x : G} {a : ZR W}, First ι f x a →
    First ι f (r w * x * (r w)⁻¹) (atom w * a)

def Above (ι : Z →* G) (r : W → G) (p : Mark N → G) : Prop :=
  ∀ v, ∃ u : Z, p v = ι u * r v.u

theorem First.br (hr : Acts ι f r) (hp : Above ι r p) (h : First ι f x a) (v : Mark N) :
    First ι f (bracket (p v) x) (diff v.u * a) := by
  obtain ⟨u,e⟩ := hp v
  have t := ((hr v.u h).inner u).add h.neg
  rw [bracket,e,show (ι u * r v.u)*x*(ι u*r v.u)⁻¹ = ι u*(r v.u*x*(r v.u)⁻¹)*(ι u)⁻¹ by group,
    Aug.diff_eq,sub_mul,one_mul,sub_eq_add_neg]
  exact t

theorem First.apply (hr : Acts ι f r) (hp : Above ι r p)
    (s : Form N) (h : First ι f x a) :
    First ι f (Form.eval r p s x) (s.lin * a) := by
  induction s generalizing x a with
  | zero => rw [Form.lin, zero_mul]; exact First.zero _ _
  | unit w => exact hr w h
  | plus s t hs ht => rw [Form.lin,add_mul]; exact (hs h).add (ht h)
  | neg s hs => rw [Form.lin,neg_mul]; exact (hs h).neg
  | push v s hs =>
    rw [Form.lin,mul_assoc]
    exact hs (First.br hr hp h _)

end
end XG.Col
