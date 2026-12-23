import LatRace

/-! Query results, including the two separate minimality properties.
In particular failure is positively certified by a cyclic character. -/
namespace XG.Lat.Query
open Cyclic.Code
open Wire (erase)
variable {k m n : ℕ}

def Miss {r : ℕ} (q : Table k m n) (x : Fin m → ℤ) (t : Fin m → ZMod r) :=
  (∀ y ∈ lattice (exactWord q), ∑ e, y e • t e = 0) ∧ ∑ e, x e • t e ≠ 0

def WordAnswer (q : Table k m n) (u : List (Fin m × Bool)) (y : Result) :=
  ∃ l : List (Fin m × Bool), y = (some (l.map erase),none) ∧
    exactWord q (FreeGroup.mk l) ∧ vector l = vector u ∧
      ∀ v : List (Fin m × Bool), exactWord q (FreeGroup.mk v) → vector v = vector u →
        l.length ≤ v.length

def CharAnswer (q : Table k m n) (u : List (Fin m × Bool)) (y : Result) :=
  ∃ (r : ℕ) (t : Fin m → ZMod r), y = (none,some (r,entriesOf t)) ∧ 2 ≤ r ∧
    Miss q (vector u) t ∧
    ∀ d : ℕ, 2 ≤ d → ∀ t' : Fin m → ZMod d, Miss q (vector u) t' → r ≤ d

theorem raw_present (a : Raw) (h : Cyclic.Code.OK a) (u : List (Fin a.2.1 × Bool)) :
    WordAnswer (table a h) u (query (a,u.map erase)) ∨
    CharAnswer (table a h) u (query (a,u.map erase)) := by
  have hh : OK (a,u.map erase) := by
    refine ⟨h,?_⟩
    intro z hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact p.1.isLt
  rcases present _ hh with ⟨w,hw,hv,hmin⟩ | ⟨r,v,hv,hr,hs,hmin⟩
  · obtain ⟨l,rfl⟩ := Wire.lift_list (m := a.2.1) w hv.1
    obtain ⟨he,hq⟩ := (accepts _ h u l).mp hv
    refine .inl ⟨l,hw,hq,he.symm,?_⟩
    intro z hz he'
    simpa only [List.length_map] using hmin _ ((accepts _ h u z).mpr ⟨he'.symm,hz⟩)
  · obtain ⟨t,rfl,hu,ht⟩ := separator_sound h hr hs
    refine .inr ⟨r,t,hv,hr,⟨(on_relations _ _).mpr ht,hu⟩,?_⟩
    intro d hd t' ht'
    exact hmin d hd (separator_complete h hd ((on_relations _ _).mp ht'.1) ht'.2)

theorem result (q : Table k m n) (u : List (Fin m × Bool)) :
    WordAnswer q u (query (input q u)) ∨ CharAnswer q u (query (input q u)) := by
  have e := raw_present _ (pack_ok (r := 2) q 0 le_rfl) u
  rw [table_pack] at e
  exact e

theorem characterization (q : Table k m n) (u : List (Fin m × Bool)) :
    ((query (input q u)).1.isSome = true ↔ vector u ∈ lattice (exactWord q)) ∧
    (vector u ∈ lattice (exactWord q) ↔ WordAnswer q u (query (input q u))) ∧
    (vector u ∉ lattice (exactWord q) ↔ CharAnswer q u (query (input q u))) := by
  have imp : WordAnswer q u (query (input q u)) → vector u ∈ lattice (exactWord q) := by
    rintro ⟨l,_,hl,hv,_⟩
    exact ⟨_,hl,hv⟩
  have neg : CharAnswer q u (query (input q u)) → vector u ∉ lattice (exactWord q) := by
    rintro ⟨_,_,_,_,⟨ht,hu⟩,_⟩ hv
    exact hu (ht _ hv)
  rcases result q u with hw | hc
  · have h' := hw
    obtain ⟨_,he,_⟩ := h'
    exact ⟨iff_of_true (by rw [he]; rfl) (imp hw),iff_of_true (imp hw) hw,
      iff_of_false (not_not.mpr (imp hw)) (fun h => neg h (imp hw))⟩
  · have h' := hc
    obtain ⟨_,_,he,_⟩ := h'
    exact ⟨iff_of_false (by rw [he]; simp) (neg hc),
      iff_of_false (neg hc) (fun h => neg hc (imp h)),iff_of_true (neg hc) hc⟩

#print axioms characterization
end XG.Lat.Query
