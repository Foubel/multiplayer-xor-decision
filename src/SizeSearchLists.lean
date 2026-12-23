import WirePrimPositive

/-!
Finite families of move and paint tables. Every typed involution table
and every typed partial sign table has an enumeration representative.
The enumeration itself uses only lists, naturals, booleans and options.
-/

namespace XG.Size.Enum
open Wire

def rows {α : Type} (a : List α) : ℕ → List (List α) :=
  Nat.rec [[]] fun _ l => a.flatMap fun x => l.map (fun v => x::v)

theorem rows_mem {α : Type} {a : List α} {n : ℕ} (f : Fin n → α)
    (h : ∀ i, f i ∈ a) : List.ofFn f ∈ rows a n := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    change List.ofFn f ∈ a.flatMap (fun x => (rows a n).map (fun v => x::v))
    exact List.mem_flatMap.mpr ⟨_,h 0,List.mem_map.mpr
      ⟨_,ih (fun i => f i.succ) (fun i => h i.succ),List.ofFn_succ.symm⟩⟩

def moves (r : Raw) (d : ℕ) : List Moves :=
  rows (rows (tuples d d) r.2.2.1) r.1

theorem display_mem (r : Raw) {d : ℕ} (f : Switch r.1 r.2.2.1 d) :
    display f ∈ moves r d :=
  rows_mem _ fun i => rows_mem _ fun x => vec_in (f i x)

def colors : List (Option Bool) := [none, some false, some true]

theorem color_mem (b : Option Bool) : b ∈ colors := by
  rcases b with _ | (_|_) <;> simp [colors]

def paints (vs : List Vec) : List Paint :=
  vs.foldr (fun v acc => colors.flatMap fun b => acc.map (fun c => (v,b)::c)) [[]]

theorem paints_mem (vs : List Vec) (g : Vec → Option Bool) :
    vs.map (fun v => (v,g v)) ∈ paints vs := by
  induction vs with
  | nil => simp [paints]
  | cons v vs ih =>
    exact List.mem_flatMap.mpr ⟨_,color_mem (g v),List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem view_mem {k d : ℕ} (hd : 0 < d) (g : Mark k d) :
    view hd g ∈ paints (tuples d k) := by
  let f (v : Vec) : Fin k → Fin d := fun i =>
    ⟨v.getD i.val 0 % d, Nat.mod_lt _ hd⟩
  have inv (v : Vec) (hv : v ∈ tuples d k) : vec (f v) = v := by
    obtain ⟨x,rfl⟩ := in_vec hv
    suffices h : f (vec x) = x by rw [h]
    funext i
    apply Fin.ext
    exact (congrArg (· % d) (get_ofFn (fun j => (x j).val) i 0)).trans
      (Nat.mod_eq_of_lt (x i).isLt)
  have he : view hd g = (tuples d k).map fun v => (v,(g (f v)).map bit) := by
    rw [view,points,List.map_map]
    apply List.map_congr_left
    intro v hv
    change (vec (f v),(g (f v)).map bit) = _
    rw [inv v hv]
  rw [he]
  exact paints_mem _ _

open Primrec

theorem rowsP {α : Type} [Primcodable α] : Primrec₂ (@rows α) := by
  refine nat_rec (g := fun (a : List α) (u : ℕ × List (List α)) =>
    a.flatMap fun x => u.2.map (fun v => x::v)) (const [[]]) ?_
  unfold Primrec₂
  apply list_flatMap fst
  unfold Primrec₂
  apply list_map (snd.comp (snd.comp fst))
  exact (list_cons.comp (snd.comp fst) snd).to₂

theorem movesP : Primrec₂ moves := by
  unfold Primrec₂ moves
  exact rowsP.comp (rowsP.comp (PR.tuplesP.comp snd snd) (fst.comp (snd.comp (snd.comp fst))))
    (fst.comp fst)

theorem paintsP : Primrec paints := by
  unfold paints
  refine list_foldr (h := fun _ (u : Vec × List Paint) =>
    colors.flatMap fun b => u.2.map (fun c => (u.1,b)::c)) Primrec.id (const [[]]) ?_
  unfold Primrec₂
  apply list_flatMap (const colors)
  unfold Primrec₂
  apply list_map (snd.comp (snd.comp fst))
  exact (list_cons.comp
    ((fst.comp (snd.comp (fst.comp fst))).pair (snd.comp fst)) snd).to₂

end XG.Size.Enum

