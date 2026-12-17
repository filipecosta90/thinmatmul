import TiltFactoryRun

/-! Tabulate the binary orientations eagerly, storing the two signed
discrepancies at each update. Even a unary multiplication routine
suffices under the page guard. The lookup tape is shared by the three
runs and is independent of both the prime and the tilt. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500
namespace ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
open IntegerChoice
open ThinMatmul.Dyadic (Pair)
open Sweep.Trial (unitCost product product_size)
open Cascade.Compile (Poly)
variable {n N j d : ℕ} {x : Pair}

def times (a : ℕ) (z : ℤ) : ℤ :=
  let k := (product a z.natAbs).length
  if z < 0 then -(k : ℤ) else k

theorem times_eq (a : ℕ) (z : ℤ) : times a z = (a:ℤ)*z := by
  simp only [times,product_size,Nat.cast_mul,Int.natCast_natAbs]
  split
  · next h => rw [abs_of_neg h,mul_neg,neg_neg]
  · next h => rw [abs_of_nonneg (not_lt.mp h)]

abbrev Tape := List (Pair × Bool)

def find (x : Pair) : Tape → Bool
  | [] => false
  | (p,y)::l => if x=p then y else find x l

structure Cache where
  den : ℕ
  left : ℤ
  right : ℤ
  rows : Tape
  cost : ℕ

def Cache.project (s : Cache) : State Bool :=
  ⟨s.den,fun i => if i then s.right else s.left,fun x => find x s.rows⟩

def Cache.update (s : Cache) (x : Pair) (n j : ℕ) (b i : Bool) : ℤ :=
  let gap := (if b=i then (n:ℤ) else 0) - weights j n i
  times (width x) (if i then s.right else s.left) + times (2*s.den) gap

/-- This amount dominates the two sign comparisons, three width and
gap differences, five unary products, the additions and two table writes.
All product operands are bounded by the displayed sum. -/
def volume (n j : ℕ) (x : Pair) (s : Cache) :=
  2*n+j+2*x.u+x.h+2*s.den+s.left.natAbs+s.right.natAbs+8

def Cache.advance (s : Cache) (x : Pair) (n j : ℕ) : Cache :=
  let b := if s.left ≤ 0 then false else decide (s.right ≤ 0)
  ⟨(product (width x) s.den).length, s.update x n j b false, s.update x n j b true,
    (x,b)::s.rows,s.cost+64*unitCost (volume n j x s)⟩

theorem Cache.advance_eq (s : Cache) (x : Pair) (n j : ℕ) :
    (s.advance x n j).project =
      IntegerChoice.apply [false,true] false n (weights j n) x s.project := by
  have test : (if s.left ≤ 0 then false else decide (s.right ≤ 0)) =
      first false s.project.num [false,true] := by
    simp [first,project]
  simp only [advance,test,project,IntegerChoice.apply,product_size]
  congr 1
  · funext i
    cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true,update,times_eq,Nat.cast_mul,Nat.cast_ofNat] <;> rfl

def build (n j : ℕ) : List Pair → Cache
  | [] => ⟨1,0,0,[],16⟩
  | x::xs => (build n j xs).advance x n j

theorem build_eq (n j : ℕ) (xs : List Pair) :
    (build n j xs).project = IntegerChoice.run [false,true] false n (weights j n) xs := by
  induction xs with
  | nil =>
    simp only [build,Cache.project,IntegerChoice.run,ite_self]
    rfl
  | cons x xs ih => rw [build,Cache.advance_eq,ih,IntegerChoice.run]

theorem rows_eq (n j : ℕ) (xs : List Pair) :
    (build n j xs).rows.map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [build,Cache.advance,List.map_cons,ih]

def cache (n j : ℕ) := build n j (ActualGains.pairs n)

theorem binary_eq (n j : ℕ) : (fun x => find x (cache n j).rows) = binary j n n :=
  congrArg State.pick (build_eq n j (ActualGains.pairs n))

def adaptive (n j M : ℕ) : Adaptive :=
  let data := cache n j
  ⟨fun t => if M^2 ≤ t then M else 0,fun t => by split <;> simp_all,fun x => find x data.rows⟩

theorem adaptive_eq (n j M : ℕ) : adaptive n j M = policy j n n M := by
  unfold adaptive policy
  rw [← binary_eq]

theorem zero_eq (n j : ℕ) : adaptive n j 0 = Adaptive.zero (binary j n n) := by
  simp [adaptive_eq,policy,Adaptive.zero]

end ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
