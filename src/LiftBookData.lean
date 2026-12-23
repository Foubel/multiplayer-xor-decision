import LiftBookDef
import LiftRunTable

/-! No numbers in a proposed chain have to be converted by choice.
Each test is a comparison of bounded natural-number lists. -/
namespace XG.LiftRun.Book
abbrev Vec := List ℕ
abbrev Layer := List Vec
abbrev Chain := List Layer
abbrev Booklet := RawGroup × Vec × Chain

def line (c : Chain) (j : ℕ) : Layer := c.getD j []
def tag (u : Vec) (e : ℕ) := u.getD e 0
def products (k : ℕ) (f : ℕ → ℕ) : Vec := (List.range k).map f
def constOne (b : RawGroup) (k : ℕ) : Vec := products k fun _ => unit b
def quot (b : RawGroup) (k : ℕ) (x y : Vec) : Vec :=
  products k fun i => mul b (tag x i) (inv b (tag y i))
def bracket (b : RawGroup) (x y : ℕ) : ℕ := mul b (mul b (mul b x y) (inv b x)) (inv b y)
def corners (b : RawGroup) (k : ℕ) (x y : Vec) : Vec :=
  products k fun i => bracket b (tag x i) (tag y i)
def isGroup (b : RawGroup) (k : ℕ) (l : Layer) :=
  constOne b k ∈ l ∧ ∀ x ∈ l, ∀ y ∈ l, quot b k x y ∈ l
def step (b : RawGroup) (k : ℕ) (s x y : Layer) :=
  ∀ u ∈ x, ∀ v ∈ s, corners b k u v ∈ y
def series (b : RawGroup) (k t : ℕ) (c : Chain) :=
  (∀ j < t, isGroup b k (line c j)) ∧
  ∀ j < t-1, step b k (line c 0) (line c j) (line c (j+1))

def atColumn (a : Raw) (u : Vec) (e : ℕ) : Vec :=
  products a.1 fun i => tag u (Wire.ask (data a) i e)
def value (b : RawGroup) (u : Vec) (w : Wire.Word) : ℕ :=
  w.foldr (fun z x => mul b (bif z.2 then tag u z.1 else inv b (tag u z.1)) x) (unit b)
def atWord (a : Raw) (b : RawGroup) (u : Vec) : Vec :=
  products a.1 fun i => value b u (Wire.read (data a) (source a) i)
def Checks (a : Raw) (b : RawGroup) (u : Vec) (c : Chain) : Prop :=
  Laws b ∧ (∀ i < a.2.2.1, tag u i < order b) ∧ series b a.1 (target a) c ∧
  (∀ e < a.2.1, atColumn a u e ∈ line c 0) ∧ atWord a b u ∉ line c (target a - 1)
def Test (a : Raw) (y : Booklet) := Checks a y.1 y.2.1 y.2.2
instance (a : Raw) (y : Booklet) : Decidable (Test a y) := by
  unfold Test Checks series isGroup step
  infer_instance
end XG.LiftRun.Book
