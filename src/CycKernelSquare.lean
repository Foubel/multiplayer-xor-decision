import CycKernel

/-!
One fixed program takes N, r, b, d, a column-major matrix, and the
label vector. No input field contains r^b, a list of generators, or a
time or size certificate. The correctness theorem quantifies over all
word widths satisfying the explicit inequalities.
-/

namespace Bits.CycKernel.Square

def encode {N : ℕ} (r b d : ℕ) (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod r) : D :=
  D.p (D.p (D.p (D.n N) (D.n r)) (D.p (D.n b) (D.n d)))
    (D.p (D.a (List.ofFn fun i : Fin N => D.a (List.ofFn fun j : Fin N => D.n (a j i))))
      (encV u))

structure Input where
  N : ℕ
  r : ℕ
  b : ℕ
  d : ℕ
  a : Fin N → Fin N → ℕ
  u : Fin N → ZMod r
  w : ℕ
  hr : 1 < r
  hb : 1 ≤ b
  hd : r < 2 ^ d
  ha : ∀ j i, a j i < r ^ b
  hw : 8 ≤ w
  hN : 2*N ≤ w
  hW : 2*(d*b)+4 ≤ w

local instance (y : Input) : NeZero y.r := ⟨(Nat.zero_lt_of_lt y.hr).ne'⟩

private def env : Env Input where
  w := Input.w
  mem y := encode y.r y.b y.d y.a y.u
  ok := Input.hw

private def compiled : C env (fun y => D.n (run y.r y.b y.a y.u).toNat) := by
  let c : C env (fun y => D.p
      (D.p (D.p (D.n y.N) (D.n y.r)) (D.p (D.n y.b) (D.n y.d)))
      (D.p (D.a (List.ofFn fun i : Fin y.N =>
        D.a (List.ofFn fun j : Fin y.N => D.n (y.a j i)))) (encV y.u))) := C.input env
  exact C.cycKernel Input.N Input.r Input.b Input.d Input.a Input.u
    Input.hr Input.hb Input.hd Input.ha Input.hN Input.hW
    c.fst.fst.fst c.fst.fst.snd c.fst.snd.fst c.fst.snd.snd c.snd.fst c.snd.snd

def program : P := compiled.code

theorem program_spec (y : Input) :
    program.run y.w (encode y.r y.b y.d y.a y.u) = D.n (run y.r y.b y.a y.u).toNat :=
  compiled.spec y

theorem program_correct (y : Input) :
    program.run y.w (encode y.r y.b y.d y.a y.u) = D.n 1 ↔
      ∀ x : Fin y.N → ZMod (y.r^y.b),
        (∀ i, ∑ j, x j * (y.a j i : ZMod (y.r^y.b)) = 0) →
          (∑ j, ((x j).val : ZMod y.r) * y.u j) = 0 := by
  rw [program_spec,← run_spec y.hb y.a y.u]
  cases run y.r y.b y.a y.u <;> simp

theorem program_on {w N r b d : ℕ} (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod r)
    (hr : 1 < r) (hb : 1 ≤ b) (hd : r < 2 ^ d) (ha : ∀ j i, a j i < r ^ b)
    (hw : 8 ≤ w) (hN : 2*N ≤ w) (hW : 2*(d*b)+4 ≤ w) :
    program.run w (encode r b d a u) = D.n 1 ↔
      ∀ x : Fin N → ZMod (r^b), (∀ i, ∑ j, x j * (a j i : ZMod (r^b)) = 0) →
        (∑ j, ((x j).val : ZMod r) * u j) = 0 :=
  program_correct ⟨N,r,b,d,a,u,w,hr,hb,hd,ha,hw,hN,hW⟩

theorem program_canonical {w N r b : ℕ} (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod r)
    (hr : 1 < r) (hb : 1 ≤ b) (ha : ∀ j i, a j i < r ^ b)
    (hw : 8 ≤ w) (hN : 2*N ≤ w) (hW : 2*(r.size*b)+4 ≤ w) :
    program.run w (encode r b r.size a u) = D.n 1 ↔
      ∀ x : Fin N → ZMod (r^b), (∀ i, ∑ j, x j * (a j i : ZMod (r^b)) = 0) →
        (∑ j, ((x j).val : ZMod r) * u j) = 0 :=
  program_on a u hr hb (Nat.lt_size_self r) ha hw hN hW

#print axioms program_on
#print axioms program_canonical
end Bits.CycKernel.Square

