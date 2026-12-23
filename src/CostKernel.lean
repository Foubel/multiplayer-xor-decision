import CostKernelFinish
import CostKernelPow
import CostKernelTest

/- The bounded program for the square modular kernel test. -/
namespace Bits

namespace Kernel
variable {N b : ℕ}

theorem enc_equations (a : Fin N → Fin N → ℕ) (ha : ∀ j i, a j i < 2 ^ b) :
    encL encV (equations b a) = D.a (List.ofFn fun i : Fin N =>
      D.a (List.ofFn fun j : Fin N => D.n (a j i))) := by
  simp only [encL, equations, List.map_ofFn, Function.comp_def, encV, ZMod.val_natCast,
    Nat.mod_eq_of_lt (ha _ _)]

theorem enc_labels (hb : 1 ≤ b) (u : Fin N → ZMod 2) :
    encV (liftLabels b u) = D.a (List.ofFn fun j : Fin N => D.n (u j).val) := by
  have hu (j : Fin N) : (u j).val < 2^b :=
    lt_of_lt_of_le (ZMod.val_lt _) (Nat.one_lt_two_pow (by omega))
  simp only [encV, liftLabels, ZMod.val_natCast, Nat.mod_eq_of_lt (hu _)]

end Kernel

def C.kernel {ι : Type} {g : Env ι} (N b : ι → ℕ)
    (a : ∀ t, Fin (N t) → Fin (N t) → ℕ) (u : ∀ t, Fin (N t) → ZMod 2)
    (hb : ∀ t, 1 ≤ b t) (ha : ∀ t j i, a t j i < 2 ^ b t)
    (hN : ∀ t, 2 * N t ≤ g.w t) (hW : ∀ t, 2 * b t + 4 ≤ g.w t)
    (cN : C g (fun t => D.n (N t))) (cb : C g (fun t => D.n (b t)))
    (ca : C g (fun t => D.a (List.ofFn fun i : Fin (N t) =>
      D.a (List.ofFn fun j : Fin (N t) => D.n (a t j i)))))
    (cu : C g (fun t => D.a (List.ofFn fun j : Fin (N t) => D.n (u t j).val))) :
    C g (fun t => D.n (Kernel.run (b t) (a t) (u t)).toNat) := by
  let m t := 2 ^ b t
  let d t := b t + 1
  let R t := Kernel.equations (b t) (a t)
  let L t := Kernel.generators (b t) (a t)
  let v t := Kernel.liftLabels (b t) (u t)
  have hm (t : ι) : 1 < m t := Nat.one_lt_two_pow (by have := hb t; omega)
  have hmd (t : ι) : m t < 2 ^ d t := Kernel.modulus_lt (b t)
  have hd (t : ι) : 2 * d t + 2 ≤ g.w t := by unfold d; have := hW t; omega
  have hn (t : ι) : N t ≤ g.w t := by have := hN t; omega
  have hR (t : ι) : (R t).length + N t ≤ g.w t := by
    rw [Kernel.length_equations, ← two_mul]
    exact hN t
  have hL (t : ι) : (L t).length ≤ g.w t := by
    rw [Kernel.length_generators]
    exact hN t
  let cm := C.powTwo b (fun t => by have := hW t; omega) cb
  let cd := cb.nadd (C.one g) (fun t => by have := hW t; omega)
  let cr := (C.one g).nadd (C.one g) (fun t => by have := g.ok t; omega)
  let cR : C g (fun t => encL encV (R t)) :=
    ca.congr fun t => (Kernel.enc_equations _ (ha t)).symm
  let cv : C g (fun t => encV (v t)) :=
    cu.congr fun t => (Kernel.enc_labels (hb t) (u t)).symm
  let cL := Wire.solveDense m N d hm hmd hd cm cN cd R hR cR
  exact Wire.test m N d (fun _ => 2) hmd hd hn
    (fun t => small (by have := g.ok t; omega)) cm cN cr L hL v cL cv

#print axioms C.kernel
#print axioms Kernel.run_spec

end Bits

/- A standalone instance using the two dimension parameters and the two
   coefficient arrays as input. The word size and all validity witnesses
   are absent from this encoded input. -/

namespace Bits.Kernel.Square

def encode {N : ℕ} (b : ℕ) (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod 2) : D :=
  D.p (D.p (D.n N) (D.n b))
    (D.p (D.a (List.ofFn fun i : Fin N => D.a (List.ofFn fun j : Fin N => D.n (a j i))))
      (encV u))

structure Input where
  N : ℕ
  b : ℕ
  a : Fin N → Fin N → ℕ
  u : Fin N → ZMod 2
  w : ℕ
  hb : 1 ≤ b
  ha : ∀ j i, a j i < 2^b
  hw : 8 ≤ w
  hN : 2*N ≤ w
  hW : 2*b+4 ≤ w

private def env : Env Input where
  w := Input.w
  mem y := encode y.b y.a y.u
  ok := Input.hw

private def compiled : C env (fun y => D.n (run y.b y.a y.u).toNat) := by
  let c : C env (fun y => D.p (D.p (D.n y.N) (D.n y.b))
      (D.p (D.a (List.ofFn fun i : Fin y.N =>
        D.a (List.ofFn fun j : Fin y.N => D.n (y.a j i)))) (encV y.u))) := C.input env
  exact C.kernel Input.N Input.b Input.a Input.u Input.hb Input.ha Input.hN Input.hW
    c.fst.fst c.fst.snd c.snd.fst c.snd.snd

def program : P := compiled.code

theorem program_spec (y : Input) :
    program.run y.w (encode y.b y.a y.u) = D.n (run y.b y.a y.u).toNat := compiled.spec y

theorem program_correct (y : Input) :
    program.run y.w (encode y.b y.a y.u) = D.n 1 ↔
      ∀ x : Fin y.N → ZMod (2^y.b),
        (∀ i, ∑ j, x j * (y.a j i : ZMod (2^y.b)) = 0) →
          (∑ j, ((x j).val : ZMod 2) * y.u j) = 0 := by
  rw [program_spec, ← run_spec y.hb y.a y.u]
  cases run y.b y.a y.u <;> simp

theorem program_on {w N b : ℕ} (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod 2)
    (hb : 1 ≤ b) (ha : ∀ j i, a j i < 2 ^ b)
    (hw : 8 ≤ w) (hN : 2*N ≤ w) (hW : 2*b+4 ≤ w) :
    program.run w (encode b a u) = D.n 1 ↔
      ∀ x : Fin N → ZMod (2^b), (∀ i, ∑ j, x j * (a j i : ZMod (2^b)) = 0) →
        (∑ j, ((x j).val : ZMod 2) * u j) = 0 :=
  program_correct ⟨N,b,a,u,w,hb,ha,hw,hN,hW⟩

#print axioms program_on
end Bits.Kernel.Square
