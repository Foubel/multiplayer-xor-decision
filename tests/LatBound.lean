import LatInhomogeneous

/-! Small independent tests. Large lifting degrees and large boxes are
never evaluated. The two positive-arity pointed examples are proofs. -/
namespace LatBoundRegression
open XG XG.Lat

def signed (r : ℕ) : List ℤ := (List.range (2*r+1)).map fun n => (n : ℤ) - r

def pair (a b : ℤ) (i : Fin 2) : ℤ := if i = 0 then a else b

/-- Equation index second, as in LatBound. -/
def system (a b c d : ℤ) (j i : Fin 2) : ℤ :=
  if i = 0 then pair a b j else pair c d j

/-- Independent two-by-two check for coefficients in {-1,0,1}.
In the rank-one case some coefficient is a unit. -/
def expected (a b c d r s : ℤ) : Bool :=
  let D := a*d - b*c
  let u := d*r - b*s
  let v := a*s - c*r
  if D ≠ 0 then decide (D ∣ u ∧ D ∣ v)
  else if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then decide (r = 0 ∧ s = 0)
  else decide (u = 0 ∧ v = 0)

def testSquares : IO Unit := do
  for a in signed 1 do
    for b in signed 1 do
      for c in signed 1 do
        for d in signed 1 do
          let A := system a b c d
          let K := kernelGenerators A
          let count := if a*d ≠ b*c then 1
            else if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 81 else 9
          unless K.card == count && (K.filter fun z =>
              a * z 0 + b * z 1 = 0 ∧ c * z 0 + d * z 1 = 0).card == count do
            throw (IO.userError s!"kernel mismatch at {(a,b,c,d)}")
          for r in signed 1 do
            for s in signed 1 do
              unless affineSolvable A (pair r s) == expected a b c d r s do
                throw (IO.userError s!"square system mismatch at {(a,b,c,d,r,s)}")

def testRectangles : IO Unit := do
  for a in signed 8 do
    for b in signed 8 do
      unless affineSolvable (fun (_ _ : Fin 1) => a) (fun _ => b) == decide (a ∣ b) do
        throw (IO.userError s!"divisibility mismatch at {(a,b)}")
  for a in signed 2 do
    for b in signed 2 do
      let A : Fin 2 → Fin 1 → ℤ := fun j _ => pair a b j
      for t in signed 2 do
        unless affineSolvable A (fun _ => t) == decide ((Int.gcd a b : ℤ) ∣ t) do
          throw (IO.userError s!"gcd mismatch at {(a,b,t)}")
  let empty : Fin 0 → Fin 1 → ℤ := fun _ _ => 0
  let noneq : Fin 2 → Fin 0 → ℤ := fun _ _ => 0
  unless affineSolvable empty (fun _ => 0) && !affineSolvable empty (fun _ => 1) &&
      affineSolvable noneq (fun _ => 0) && (kernelGenerators noneq).card == 81 &&
      (kernelGenerators (fun (_ _ : Fin 0) => (0 : ℤ))).card == 1 do
    throw (IO.userError "empty variable or equation set")
  let twice : Fin 2 → Fin 1 → ℤ := fun _ _ => 2
  unless (kernelGenerators twice).card == 33 &&
      decide (pair (-1) 1 ∈ kernelGenerators twice) do
    throw (IO.userError "loss of integral generator at a nonunit pivot")

def testProjection : IO Unit := do
  let none : Table 0 1 0 := fun i => Fin.elim0 i
  for z in signed 2 do
    unless member none (fun _ => z) && (coefficients none (fun _ => z)).card == 1 do
      throw (IO.userError s!"empty player set at {z}")
  unless pointedMember none 0 (fun _ => 0) do
    throw (IO.userError "empty pointed vector")
  let empty : Table 2 0 1 := fun _ _ => 0
  unless member empty (fun _ => 0) && (coefficients empty (fun _ => 0)).card == 1 do
    throw (IO.userError "empty clause set")
  let one : Table 1 1 1 := fun _ _ => 0
  let y : RatPoly.Ind 1 1 1 → ℤ := fun j => if j.val = 1 then 1 else 0
  unless memberAt one 0 (fun _ => 1) &&
      (emit 1 1 1 y 0 == 1) &&
      List.ofFn (Cyclic.Origin.extend (1 : Fin 3) (fun e => (e.val.val : ℤ)+1)) == [1,-4,3] do
    throw (IO.userError "degree-zero projection or pointed restoration")
  -- At degree one the Gram columns are [1,1,1], [1,2,3], [1,3,5].
  -- Inspect the coefficients only. The corresponding search box is too large.
  let A := augmented one 1
  let rhs := prescribed 1 1 (fun _ => (-1 : ℤ))
  let rows := List.ofFn fun j => List.ofFn fun i => A j (.inl i)
  let counts := List.ofFn fun j => A j (.inr 0)
  let N := (RatPoly.cols 1 1 1).length
  let d := affineExponent A rhs
  let R := (N+1) * minorSize N d
  unless rows == [[1,1,1],[1,2,3],[1,3,5]] && counts == [0,1,2] &&
      List.ofFn (fun i => rhs (.inl i)) == [0,0,0] && rhs (.inr 0) == -1 &&
      N == 3 && d == 3 && R == 12288 && (2*R+1)^N == 14845218988033 do
    throw (IO.userError "augmented Gram matrix or right-hand side")

/-- The nonzero singleton tested at degree zero above is rejected at exact degree. -/
example : member (fun (_ : Fin 1) (_ : Fin 1) => (0 : Fin 1)) (fun _ => 1) = false := by
  rw [member_normalized _ 0 _ (by decide)]
  simp

def duplicates : Table 1 2 1 := fun _ _ => 0
def distinct : Table 1 2 2 := fun _ => id

/-- The signed word [+1,-0] cancels when the question labels agree. -/
example : pointedMember duplicates 0 (dropBase 0 (pair (-1) 1)) = true := by
  have h : member duplicates (pair (-1) 1) = true := by
    rw [member_words]
    refine ⟨FreeGroup.of (1 : Fin 2) * (FreeGroup.of 0)⁻¹, ?_, ?_⟩
    · intro i
      simp [duplicates]
    · funext e
      fin_cases e <;> simp [exponents,pair]
  rw [member_normalized duplicates 0 _ (by decide),Bool.and_eq_true] at h
  exact h.2

/-- The same zero-sum vector fails when the reading map is the identity. -/
example : pointedMember distinct 0 (dropBase 0 (pair (-1) 1)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm : member distinct (pair (-1) 1) = true := by
    rw [member_normalized distinct 0 _ (by decide),h]
    simp [Fin.sum_univ_two,pair]
  obtain ⟨w,hw,he⟩ := (member_words _ _).mp hm
  have hw0 : w = 1 := by simpa [distinct] using hw 0
  have hx := congrFun he 1
  simp [hw0,pair] at hx

def tests : IO Unit := do
  testSquares
  testRectangles
  testProjection
  IO.println "81 kernels, 1143 affine systems, empty cases and projection checks passed"

#eval tests
end LatBoundRegression
