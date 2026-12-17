import StraightCatalogWork

/-! Explicit coordinate arithmetic over a fixed integer algebra. A matrix
column is a sum of products of input coordinates with fixed structure
constants. Every partial sum, including those inside the matrix, is bounded. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ThinMatmul.BudgetTransfer.AlgebraDots
open IntegralAlgebra SmoothOrders ScanCircuit
variable {a m b c k : ℕ} {A : Type} [Lean.Grind.CommRing A]

abbrev Row (a : ℕ) := Fin a → ℤ
abbrev Table (a : ℕ) := Fin a → Fin a → Row a

/-- Construct all entries before exposing a row for subsequent reads. -/
def save {X : Type} (f : Fin a → X) : Fin a → X :=
  let xs := List.ofFn f
  fun i => xs.get ⟨i.val,by simp [xs]⟩

@[simp] theorem save_eq {X : Type} (f : Fin a → X) : save f = f := by
  funext i
  simp [save]

def dot (x y : Row a) : List ℤ :=
  (List.finRange a).map fun j => x j * y j

def matrix (T : Table a) (x : Row a) (i j : Fin a) :=
  (dot (T i j) x).sum

def product (T : Table a) (x y : Row a) : Row a :=
  save fun i => (dot (matrix T x i) y).sum

def coordinates (D : Copies.Coordinates ℤ A a) (x : A) : Row a := fun i => D.coord i x

def constants (D : Copies.Coordinates ℤ A a) : Table a :=
  fun i j k => D.coord i (D.base j * D.base k)

theorem matrix_eq (D : Copies.Coordinates ℤ A a) (x : A) (i j : Fin a) :
    matrix (constants D) (coordinates D x) i j = D.coord i (x*D.base j) := by
  rw [Lean.Grind.CommSemiring.mul_comm x,CoordinateBatch.shift]
  rfl

theorem product_eq (D : Copies.Coordinates ℤ A a) (x y : A) :
    product (constants D) (coordinates D x) (coordinates D y) = coordinates D (x*y) := by
  funext i
  simp only [product,save_eq,coordinates]
  rw [CoordinateBatch.shift]
  unfold dot
  change _ = ((List.finRange a).map _).sum
  congr 2
  funext j
  exact congrArg (· * D.coord j y) (matrix_eq D x i j)

def narrow (x : Row a) (b : ℕ) := ∀ j, (x j).natAbs ≤ 2^b

theorem dot_bound (x y : Row a) (hx : narrow x b) (hy : narrow y c)
    (ha : a ≤ 2^k) (zs : List ℤ) (hz : zs.Sublist (dot x y)) :
    zs.sum.natAbs ≤ 2^(b+c+k) := by
  have bound (z : ℤ) (h : z ∈ zs) : z.natAbs ≤ 2^(b+c) := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (hz.subset h)
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul (hx j) (hy j)
  have hsum : zs.sum.natAbs ≤ zs.length*2^(b+c) := by
    clear hz
    induction zs with
    | nil => simp
    | cons z zs ih =>
      rw [List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (_*_)]
      exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (bound z List.mem_cons_self)
        (ih fun u h => bound u (List.mem_cons_of_mem _ h)))
  have len : zs.length ≤ a := hz.length_le.trans_eq (by simp [dot])
  rw [pow_add _ (b+c),mul_comm]
  exact hsum.trans (Nat.mul_le_mul_right _ (len.trans ha))

structure Limits (T : Table a) (x y : Row a) (e : ℕ) : Prop where
  left : ∀ i j, ∀ zs : List ℤ, zs.Sublist (dot (T i j) x) → zs.sum.natAbs ≤ 2^e
  right : ∀ i, ∀ zs : List ℤ, zs.Sublist (dot (matrix T x i) y) → zs.sum.natAbs ≤ 2^e

theorem safe (T : Table a) (hT : ∀ i j, narrow (T i j) 0)
    (ha : a ≤ 2^k) {x y : Row a} (hx : narrow x b) (hy : narrow y c) :
    Limits T x y (b+c+2*k) := by
  have left (i j : Fin a) := dot_bound _ _ (hT i j) hx ha
  constructor
  · exact fun i j zs sub => (left i j zs sub).trans (Nat.pow_le_pow_right (by decide) (by omega))
  intro i zs sub
  have h : narrow (matrix T x i) (0+b+k) := fun j => left i j _ (List.Sublist.refl _)
  exact (dot_bound _ _ h hy ha zs sub).trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Two scalar operations per dot entry, a multiplication and an
accumulation. The inner dots are counted every time they are used. -/
def cost (T : Table a) (x y : Row a) :=
  ((List.finRange a).map fun i =>
    ((List.finRange a).map fun j => 2*(dot (T i j) x).length).sum +
    2*(dot (matrix T x i) y).length).sum

theorem cost_eq (T : Table a) (x y : Row a) :
    cost T x y = a * (a * (2*a) + 2*a) := by
  simp only [cost,dot,List.length_map,List.length_finRange,List.map_const',List.sum_replicate_nat]

theorem tower_safe (hm : 0 < m) (size : m ≤ 2^k) {x y : E m}
    (hx : Height (orders m) x (2^b)) (hy : Height (orders m) y (2^c)) :
    Limits (constants (tower m).D) (coordinates (tower m).D x) (coordinates (tower m).D y)
      (b+c+2*k) := by
  exact safe _ (fun i j l => tower_product m i j l) ((rank_bound hm).trans size) hx hy

end ThinMatmul.BudgetTransfer.AlgebraDots
