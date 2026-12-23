import CayNIntegralSeed
import CayNecessity

/-!
Le réseau entier des exposants des lectures de profondeur trois est
engendré soit par le vecteur primitif des marges, soit par son double.
Les deux inclusions dans le cas non cyclique sont indépendantes de la
construction des relations en toute profondeur.
-/
namespace XG.Cayley

def marginVector (G : Type) (r : ℤ) (x : Bool × G) : ℤ := if x.1 then -r else r

noncomputable section
open scoped Classical

/-- Réseau de degré au plus deux des mots signés non pointés. -/
def O₂ (G : Type) [Group G] : Set (Bool × G → ℤ) :=
  {u | ∃ w : FreeGroup (Bool × G),
    (∀ a : G, FreeGroup.map (questions a) w ∈ delta (FreeGroup G) 3) ∧
    (exponents _ w).toAdd = u}

namespace Integral

variable {G : Type} [Group G] {r s : ℤ}

def Realizes (G : Type) [Group G] (r : ℤ) : Prop :=
  ∃ w : FreeGroup (Bool × G),
    (∀ a : G, FreeGroup.map (questions a) w ∈ delta (FreeGroup G) 3) ∧ Nec.v w = r

theorem exp_form (w : FreeGroup (Bool × G))
    (h : ∀ a : G, FreeGroup.map (questions a) w ∈ delta (FreeGroup G) 3) :
    (exponents _ w).toAdd = marginVector G (Nec.v w) := by
  funext x
  rw [← Nec.count_eq]
  rcases x with ⟨b,i⟩
  cases b
  · exact Nec.even_count w h i
  · exact Nec.odd_count w h i

theorem Realizes.mem (h : Realizes G r) : marginVector G r ∈ O₂ G := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨w,hw,exp_form w hw⟩

theorem Realizes.add (h : Realizes G r) (g : Realizes G s) : Realizes G (r+s) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := g
  refine ⟨x*y,fun a => ?_,Nec.linear_mul _ _ _⟩
  rw [map_mul]
  exact Subgroup.mul_mem _ (hx a) (hy a)

theorem Realizes.scale (h : Realizes G r) (z : ℤ) : Realizes G (z*r) := by
  obtain ⟨x,hx,rfl⟩ := h
  refine ⟨x^z,fun a => ?_,?_⟩
  · rw [map_zpow]
    exact Subgroup.zpow_mem _ (hx a) _
  · simp [Nec.v,Nec.count,Nec.linear,toAdd_zpow]

theorem doubled_realizes (G : Type) [Group G] [Fintype G] : Realizes G 2 :=
  ⟨doubled (seed G),doubled_seed,v_doubled G⟩

theorem v_even (w : FreeGroup (Bool × G))
    (h : ∀ a : G, FreeGroup.map (questions a) w ∈ delta (FreeGroup G) 3)
    (hu : sign w = 1) : (2 : ℤ) ∣ Nec.v w := by
  have he : (sign w).toAdd = 0 := congrArg Multiplicative.toAdd hu
  rw [sign_exp,← Nec.count_eq,Nec.odd_count w h,Int.cast_neg,neg_eq_zero] at he
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he

theorem primitive_realizes [Fintype G] (w : FreeGroup (Bool × G))
    (h : ∀ a : G, FreeGroup.map (questions a) w ∈ delta (FreeGroup G) 3)
    (hu : sign w ≠ 1) : Realizes G 1 := by
  have he : (Nec.v w : ZMod 2) = 1 :=
    (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ (Nec.v_ne w h hu)
  have hz : ((Nec.v w - 1 : ℤ) : ZMod 2) = 0 := by rw [Int.cast_sub,Int.cast_one,he,sub_self]
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have g : Realizes G (Nec.v w) := ⟨w,h,rfl⟩
  have a := g.add ((doubled_realizes G).scale (-z))
  rw [show Nec.v w + -z * 2 = 1 by omega] at a
  exact a

end Integral

open Integral
variable {G : Type} [Group G] [Fintype G]

/-- Le double du vecteur primitif est toujours réalisable en degré deux. -/
theorem O₂_double (G : Type) [Group G] [Fintype G] (r : ℤ) :
    marginVector G (2*r) ∈ O₂ G := by
  rw [mul_comm]
  exact ((doubled_realizes G).scale r).mem

/-- Une seule relation impaire suffit à obtenir le réseau primitif entier. -/
theorem O₂_cyclic (h : ∃ w : FreeGroup (Bool × G),
    (∀ a : G, FreeGroup.map (questions a) w ∈ delta (FreeGroup G) 3) ∧ sign w ≠ 1) :
    O₂ G = Set.range (marginVector G) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨Nec.v w,(exp_form w hw).symm⟩
  · obtain ⟨w,hw,hu⟩ := h
    rintro _ ⟨r,rfl⟩
    have e := (primitive_realizes w hw hu).scale r
    rw [mul_one] at e
    exact e.mem

theorem O₂_even (h : ∀ w : FreeGroup (Bool × G),
    (∀ a : G, FreeGroup.map (questions a) w ∈ delta (FreeGroup G) 3) → sign w = 1) :
    O₂ G = Set.range (fun r : ℤ => marginVector G (2*r)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨r,hr⟩ := v_even w hw (h w hw)
    exact ⟨r,by rw [exp_form w hw,hr]⟩
  · rintro _ ⟨r,rfl⟩
    exact O₂_double G r

/-- S'il existe un Sylow 2 non cyclique, le réseau d'ordre deux est
exactement constitué des multiples pairs du vecteur des marges. -/
theorem O₂_noncyclic (h : ∃ P : Sylow 2 G, ¬IsCyclic P) :
    O₂ G = Set.range (fun r : ℤ => marginVector G (2*r)) := by
  apply O₂_even
  intro w hw
  obtain ⟨P,hP⟩ := h
  by_contra hu
  exact hP (necessary w hw hu P)

#print axioms XG.Cayley.O₂_double
#print axioms XG.Cayley.O₂_cyclic
#print axioms XG.Cayley.O₂_noncyclic

end
end XG.Cayley
