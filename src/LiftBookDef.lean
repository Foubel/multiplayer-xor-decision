import WirePrimBase

/-! A multiplication table for a candidate finite obstruction. -/
namespace XG.LiftRun.Book
abbrev RawGroup := ℕ × ℕ × List ℕ × List (List ℕ)
def order (b : RawGroup) := b.1
def unit (b : RawGroup) := b.2.1
def inv (b : RawGroup) (x : ℕ) := b.2.2.1.getD x 0
def mul (b : RawGroup) (x y : ℕ) := (b.2.2.2.getD x []).getD y 0

def Laws (b : RawGroup) : Prop :=
  unit b < order b ∧
  ∀ x < order b,
    inv b x < order b ∧ mul b (unit b) x = x ∧ mul b x (unit b) = x ∧
      mul b (inv b x) x = unit b ∧
      ∀ y < order b, mul b x y < order b ∧
        ∀ z < order b, mul b (mul b x y) z = mul b x (mul b y z)

instance (b : RawGroup) : Decidable (Laws b) := by unfold Laws; infer_instance

structure Rep (b : RawGroup) {G : Type} [Group G] (σ : G → ℕ) : Prop where
  inj : Function.Injective σ
  lt : ∀ x, σ x < order b
  surj : ∀ i < order b, ∃ x, σ x = i
  one : σ 1 = unit b
  inverse : ∀ x, σ x⁻¹ = inv b (σ x)
  product : ∀ x y, σ (x*y) = mul b (σ x) (σ y)
end XG.LiftRun.Book
