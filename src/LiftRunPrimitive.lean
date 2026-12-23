import LiftRunDepth
import WirePrimNegative

/-! Primitive recursion for the depth test, uniformly in both the
signed input word and the truncation degree. -/
namespace XG.LiftRun
open Primrec
open Wire (Word)
namespace Fox

theorem negateP : Primrec negate :=
  list_map Primrec.id ((fst.comp snd).pair (Primrec.not.comp (snd.comp snd))).to₂

theorem prependP : Primrec₂ prepend := by
  unfold Primrec₂ prepend
  apply list_map snd
  exact ((list_cons.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂

theorem singleP : Primrec₂ single := by
  unfold Primrec₂ single
  exact Primrec.ite (Primrec.eq.comp (fst.comp snd) fst)
    (Primrec.ite (Primrec.eq.comp (snd.comp snd) (const true)) (const [([],true)])
      (list_cons.comp ((list_cons.comp snd (const [])).pair (const false)) (const [])))
    (const [])

theorem wordP : Primrec₂ word := by
  unfold Primrec₂ word
  refine list_foldr (h := fun a (z : Letter × Poly) => single a.1 z.1 ++ prepend z.1 z.2)
    snd (const []) ?_
  exact (list_append.comp (singleP.comp (fst.comp fst) (fst.comp snd))
    (prependP.comp (fst.comp snd) (snd.comp snd))).to₂

theorem termP : Primrec₂ term := by
  unfold Primrec₂ term
  have hp := wordP.comp (fst (α := ℕ) (β := Term)) (fst.comp snd)
  exact Primrec.ite (Primrec.eq.comp (snd.comp snd) (const true)) hp (negateP.comp hp)

theorem deriveP : Primrec₂ derive := by
  unfold Primrec₂ derive
  apply list_flatMap fst
  exact (termP.comp (snd.comp fst) snd).to₂

theorem lettersP : Primrec letters := by
  unfold letters
  apply list_flatMap Primrec.id
  unfold Primrec₂
  apply list_map (fst.comp snd)
  exact (fst.comp snd).to₂

theorem countsP : Primrec counts := by
  refine list_foldr (h := fun (_ : Poly) (z : Term × ℕ × ℕ) =>
    if z.1.2 then (z.2.1+1,z.2.2) else (z.2.1,z.2.2+1)) Primrec.id (const (0,0)) ?_
  unfold Primrec₂
  exact Primrec.ite (Primrec.eq.comp (snd.comp (fst.comp snd)) (const true))
    ((succ.comp (fst.comp (snd.comp snd))).pair (snd.comp (snd.comp snd)))
    ((fst.comp (snd.comp snd)).pair (succ.comp (snd.comp (snd.comp snd))))

theorem balancedP : Primrec balanced :=
  (Primrec.eq.comp (fst.comp countsP) (snd.comp countsP)).decide

theorem inputP : Primrec input :=
  list_cons.comp (Primrec.id.pair (const true)) (const [([],false)])

theorem memP : PrimrecRel (fun i (l : List ℕ) => i ∈ l) := by
  have hp : PrimrecPred (fun z : ℕ × List ℕ => ∃ j ∈ z.2, z.1 = j) :=
    Wire.PR.anyIn snd (Primrec.eq.comp (fst.comp fst) snd)
  exact hp.of_eq (by simp)

theorem uniqueP : Primrec unique := by
  refine list_foldr (h := fun (_ : List ℕ) (z : ℕ × List ℕ) =>
    if z.1 ∈ z.2 then z.2 else z.1::z.2) Primrec.id (const []) ?_
  unfold Primrec₂
  exact Primrec.ite (memP.comp (fst.comp snd) (snd.comp snd))
    (snd.comp snd) (list_cons.comp (fst.comp snd) (snd.comp snd))

theorem nextP : Primrec next := by
  unfold next
  apply list_flatMap Primrec.id
  unfold Primrec₂
  apply list_map (uniqueP.comp (lettersP.comp snd))
  exact (deriveP.comp (snd.comp fst) snd).to₂

theorem okP : PrimrecPred OK :=
  Wire.PR.allIn Primrec.id (Primrec.eq.comp (balancedP.comp snd) (const true))

theorem stepP : Primrec step :=
  Primrec.ite (.and (Primrec.eq.comp snd (const true)) (okP.comp fst))
    ((nextP.comp fst).pair (const true)) (const ([],false))

theorem roundsP : Primrec₂ rounds :=
  nat_rec (g := fun (_ : State) (z : ℕ × State) => step z.2)
    Primrec.id (stepP.comp (snd.comp snd)).to₂

end Fox

theorem primrec_depth : Primrec₂ depth := by
  unfold Primrec₂
  have hi := (list_cons.comp (Fox.inputP.comp (snd (α := ℕ) (β := Word))) (const [])).pair (const true)
  exact (snd.comp (Fox.roundsP.comp hi fst)).of_eq fun _ => depth_rounds _ _

#print axioms primrec_depth
end XG.LiftRun
