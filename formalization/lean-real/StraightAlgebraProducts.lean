import StraightAlgebraDots

/-! Parenthesize a stopped coefficient as a product of its individual
edge labels. Row materialization prevents recomputing the tail of a
product once for every requested coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ThinMatmul.BudgetTransfer.AlgebraDots
open IntegralAlgebra SmoothOrders
variable {a m b c k : ℕ} {A : Type} [Lean.Grind.CommRing A]

def value (xs : List A) := xs.foldr (· * ·) 1

theorem append (xs ys : List A) : value (xs++ys) = value xs * value ys := by
  induction xs with
  | nil => exact (Lean.Grind.Semiring.one_mul _).symm
  | cons x xs ih =>
    change x*value (xs++ys) = x*value xs*value ys
    rw [ih,Lean.Grind.Semiring.mul_assoc]

def evaluate (T : Table a) (start : Row a) : List (Row a) → Row a
  | [] => start
  | x::xs => product T x (evaluate T start xs)

variable (D : Copies.Coordinates ℤ A a)

def compile (xs : List A) :=
  evaluate (constants D) (coordinates D 1) (xs.map (coordinates D))

theorem compile_eq (xs : List A) : compile D xs = coordinates D (value xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change product (constants D) (coordinates D x) (compile D xs) =
      coordinates D (x * value xs)
    rw [ih,product_eq]

/-- One ordered list of dot-product operations per materialized row. -/
def work (xs : List A) : ℕ :=
  (xs.tails.map fun suffix => match suffix with
    | [] => 0
    | x::ys => cost (constants D) (coordinates D x) (compile D ys)).sum

theorem work_eq (xs : List A) : work D xs = xs.length * (a * (a * (2*a) + 2*a)) := by
  induction xs with
  | nil => simp [work]
  | cons x xs ih =>
    rw [work,List.tails_cons,List.map_cons,List.sum_cons]
    change cost (constants D) (coordinates D x) (compile D xs) + work D xs = _
    rw [cost_eq,ih,List.length_cons,Nat.succ_mul xs.length,add_comm]

theorem height (hm : 0 < m) (size : m ≤ 2^k)
    (xs : List (E m)) (small : ∀ x ∈ xs, Height (orders m) x (2^b)) :
    Height (orders m) (value xs) (2^(xs.length*(b+2*k))) := by
  induction xs with
  | nil => exact one_bits m _
  | cons x xs ih =>
    rw [List.length_cons,show (xs.length+1)*(b+2*k) = b+xs.length*(b+2*k)+2*k by ring]
    exact product_bits hm size (small x List.mem_cons_self)
      (ih (fun z hz => small z (List.mem_cons_of_mem _ hz)))

theorem limits_mono {T : Table a} {x y : Row a} (p : Limits T x y b) (le : b ≤ c) :
    Limits T x y c :=
  ⟨fun i j l h => (p.left i j l h).trans (Nat.pow_le_pow_right (by decide) le),
   fun i l h => (p.right i l h).trans (Nat.pow_le_pow_right (by decide) le)⟩

theorem safe_tail (hm : 0 < m) (size : m ≤ 2^k)
    (xs : List (E m)) (small : ∀ x ∈ xs, Height (orders m) x (2^b))
    (x : E m) (ys : List (E m)) (suffix : x::ys <:+ xs) :
    let D := (tower m).D
    Limits (constants D) (coordinates D x) (compile D ys) (xs.length*(b+2*k)) := by
  intro D
  rw [compile_eq]
  have a := small x (suffix.subset List.mem_cons_self)
  have p := height hm size ys (fun z hz => small z (suffix.subset (List.mem_cons_of_mem _ hz)))
  refine limits_mono (tower_safe hm size a p) ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ suffix.length_le)
  rw [List.length_cons]
  exact le_of_eq (by ring)

end ThinMatmul.BudgetTransfer.AlgebraDots
