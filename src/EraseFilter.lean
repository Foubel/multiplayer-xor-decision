import EraseBase

/-! Drop the origin before computing a lower bound for the remaining length.
All statements hold for raw data. The check never presupposes well-formedness. -/
namespace XG.Marked.Filter
open XG.LiftRun (Raw data source)
open XG.Wire (Word)

def keep (p : ℕ × Bool) : Bool := p.1 != 0

def drop : FreeGroup ℕ →* FreeGroup ℕ :=
  FreeGroup.lift fun e => if e = 0 then 1 else FreeGroup.of e

theorem drop_mk (w : Word) :
    drop (FreeGroup.mk w) = FreeGroup.mk (w.filter keep) := by
  induction w with
  | nil => exact map_one _
  | cons p w ih =>
    obtain ⟨e,b⟩ := p
    have H : FreeGroup.mk ((e,b) :: w) =
        (if b then FreeGroup.of e else (FreeGroup.of e)⁻¹) * FreeGroup.mk w := by
      cases b <;> rfl
    have ho : drop (FreeGroup.of e) = if e = 0 then 1 else FreeGroup.of e :=
      FreeGroup.lift_apply_of
    rw [H,map_mul,ih]
    by_cases h : e = 0 <;> cases b <;> simp [List.filter_cons,keep,h,ho] <;> rfl

variable (a : Raw) (i : ℕ)

def obs (v : Word) := (Wire.read (data (growRaw a)) (rawWrap v) i).filter keep

theorem app (u v : Word) : obs a i (u ++ v) = obs a i u ++ obs a i v := by
  simp only [obs,Wire.read,rawWrap,List.flatMap_append,List.map_append,List.filter_append]

theorem origin : Wire.ask (data (growRaw a)) i 0 = 0 := by
  simp only [Wire.ask,growRaw,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases a.2.2.2.2.1[i]? <;> rfl

theorem size (v : Word) : (obs a i v).length ≤ v.length := by
  induction v with
  | nil => simp [obs,Wire.read,rawWrap]
  | cons p v ih =>
    have H : (obs a i [p]).length ≤ 1 := by
      obtain ⟨e,b⟩ := p
      cases b <;> by_cases he : Wire.ask (data (growRaw a)) i (e+1) = 0 <;>
        simp [obs,Wire.read,rawWrap,List.filter_cons,keep,origin,he]
    rw [show p::v = [p] ++ v by rfl,app,List.length_append,List.length_append]
    exact Nat.add_le_add H ih

theorem obs_inv (v : Word) : obs a i (FreeGroup.invRev v) = FreeGroup.invRev (obs a i v) := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    rw [FreeGroup.invRev_cons,app,ih,show p::v = [p] ++ v by rfl,app,FreeGroup.invRev_append]
    have H : obs a i (FreeGroup.invRev [p]) = FreeGroup.invRev (obs a i [p]) := by
      obtain ⟨e,b⟩ := p
      cases b <;> by_cases he : Wire.ask (data (growRaw a)) i (e+1) = 0 <;>
        simp [obs,Wire.read,rawWrap,FreeGroup.invRev,List.filter_cons,keep,origin,he]
    rw [H]

theorem agree (v : Word) (h : Matches a v) (hi : i < a.1) :
    FreeGroup.mk (obs a i v) = FreeGroup.mk (obs a i (source a)) := by
  have he := congrArg drop (FreeGroup.reduce.exact (h.2.2.1 i hi))
  rw [drop_mk,drop_mk] at he
  exact he

theorem cancel (v : Word) (h : Matches a (source a ++ FreeGroup.invRev v)) (hi : i < a.1) :
    FreeGroup.mk (obs a i v) = 1 := by
  have he := agree a i _ h hi
  rwa [app,obs_inv,←FreeGroup.mul_mk,←FreeGroup.inv_mk,mul_eq_left,inv_eq_one] at he

end XG.Marked.Filter
