import TowerSetup
import ResidueFinish

/-! Evaluate integral answers from localized arithmetic expressions.
The evaluator starts with M. Its structure table, its root-power
lookups and all runtime dimensions use the computed factor list.
A batch shares the table and factor scan across all answers. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr
open Fourier (Order rank)
open SmoothOrders (orders)
open BudgetTransfer.AlgebraDots
open Cascade.Compile (Poly)
variable {M N t : ℕ}

/-- Only the proof of factor membership needs transport. -/
def inputPart (l : List Order) (eq : l = orders M) (p : Part M) : Fourier.Part l :=
  ⟨p.q,eq.symm ▸ p.chosen,p.b,p.le⟩

def runtime (B : ℕ) (l : List Order) (eq : l = orders M) (T : Table (rank l)) :
    Expr M → Row (rank l)
  | .int a => scalar (rank l) (M*B+1) a
  | .inv => scalar (rank l) (M*B+1) (-(B:ℤ))
  | .rootPower p e =>
    let u := Digits.vector l (inputPart l eq p) e
    save fun i => u i % ((M*B+1:ℕ):ℤ)
  | .neg a => minus (M*B+1) (runtime B l eq T a)
  | .add a b => plus (M*B+1) (runtime B l eq T a) (runtime B l eq T b)
  | .mul a b => times (M*B+1) T (runtime B l eq T a) (runtime B l eq T b)

theorem runtime_eq (B : ℕ) (T : Table (arity M)) (x : Expr M) :
    runtime B (orders M) rfl T x = x.run B T := by
  induction x with
  | int a => rfl
  | inv => rfl
  | rootPower p e => rfl
  | add x y hx hy => rw [runtime,run,hx,hy]
  | neg x hx => rw [runtime,run,hx]
  | mul x y hx hy => rw [runtime,run,hx,hy]

def finish (B : ℕ) (l : List Order) (eq : l = orders M) (T : Table (rank l))
    (x : Expr M) : Row (arity M) :=
  let u := runtime B l eq T x
  let row := save fun i => Residue.signed (M*B+1) (u i)
  cast (congrArg (fun a => Row (rank a)) eq) row

theorem finish_eq (B : ℕ) (l : List Order) (eq : l = orders M) (x : Expr M) :
    finish B l eq (Digits.table l) x = x.decode B := by
  subst l
  simp only [finish,cast_eq,runtime_eq,decode,reduced]

def solve (hm : 0 < M) (t : ℕ) (x : Expr M) : Row (arity M) :=
  let a := Digits.factor M hm
  finish (shift t) a.out.1 a.ok (Digits.table a.out.1) x

def batch (hm : 0 < M) (t : ℕ) (xs : List (Expr M)) : List (Row (arity M)) :=
  let a := Digits.factor M hm
  let T := Digits.table a.out.1
  xs.map (finish (shift t) a.out.1 a.ok T)

theorem solve_eq (hm : 0 < M) (t : ℕ) (x : Expr M) : solve hm t x = x.decode (shift t) :=
  finish_eq _ _ _ _

theorem batch_eq (hm : 0 < M) (t : ℕ) (xs : List (Expr M)) :
    batch hm t xs = xs.map (decode (shift t)) := by
  simp only [batch,← funext (finish_eq (shift t) _ (Digits.factor M hm).ok)]

def solveCharge (hm : 0 < M) (N t : ℕ) (x : Expr M) :=
  (Digits.factor M hm).out.2 + x.total N t

/-- Charge for one initialization and all rows, with a conservative
allowance for rebuilding the table at every output. -/
def batchCharge (hm : 0 < M) (N t : ℕ) (xs : List (Expr M)) :=
  (Digits.factor M hm).out.2 + Digits.tableCost (orders M) +
    (xs.map (total N t)).sum

def Answers (hm : 0 < M) (t : ℕ) (x : Expr M) (y : E M) : Prop :=
  x.eval hm = (extension hm).h.map y ∧ ∀ i, ((tower M).D.coord i y).natAbs ≤ 2^t

theorem solve_polynomial :
    ∃ k : ℕ, ∀ {M N t : ℕ} (hm : 0 < M), M ≤ N → t ≤ N →
      ∀ (x : Expr M), x.size ≤ N → ∀ y : E M, x.eval hm = (extension hm).h.map y →
      (∀ i, ((tower M).D.coord i y).natAbs ≤ 2^t) →
      solve hm t x = coordinates (tower M).D y ∧ x.Safe N t ∧
        solveCharge hm N t x ≤ (N+2)^k := by
  obtain ⟨a,f⟩ := Digits.factorPrice_poly Poly.linear
  obtain ⟨k,lim⟩ := (((Poly.linear.add (Poly.constant 2)).power a).add cap_poly)
  refine ⟨k,?_⟩
  intro M N t hm hn ht x xs y ok height
  obtain ⟨eq,legal,paid⟩ := recover hm hn ht x xs y ok height
  have h := (Digits.factor M hm).paid.trans ((f M).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) a))
  exact ⟨(solve_eq hm t x).trans eq,legal,(Nat.add_le_add h paid).trans (lim N)⟩

theorem batch_le (hm : 0 < M) (hn : M ≤ N) (ht : t ≤ N)
    {xs : List (Expr M)} {ys : List (E M)} (ok : List.Forall₂ (Answers hm t) xs ys)
    (small : ∀ x ∈ xs, x.size ≤ N) :
    batch hm t xs = ys.map (coordinates (tower M).D) ∧ (∀ x ∈ xs, x.Safe N t) ∧
    batchCharge hm N t xs ≤ Digits.setupPrice M + xs.length * cap N := by
  rw [batch_eq]
  have h : xs.map (decode (shift t)) = ys.map (coordinates (tower M).D) ∧
      (∀ x ∈ xs, x.Safe N t) ∧ (xs.map (total N t)).sum ≤ xs.length * cap N := by
    induction ok with
    | nil => simp
    | @cons x y xs ys p _ ih =>
      obtain ⟨eq,legal,paid⟩ := recover hm hn ht x (small x List.mem_cons_self) y p.1 p.2
      obtain ⟨a,b,c⟩ := ih (fun z hz => small z (List.mem_cons_of_mem _ hz))
      rw [List.map_cons,List.map_cons,eq,a,List.map_cons,List.sum_cons,List.length_cons,
        Nat.succ_mul,add_comm (_*_)]
      exact ⟨rfl,List.forall_mem_cons.mpr ⟨legal,b⟩,Nat.add_le_add paid c⟩
  exact ⟨h.1,h.2.1,Nat.add_le_add (Nat.add_le_add
    (Digits.factor M hm).paid (Digits.table_bound hm)) h.2.2⟩

theorem batch_polynomial :
    ∃ k : ℕ, ∀ {M N t : ℕ} (hm : 0 < M), M ≤ N → t ≤ N →
      ∀ (xs : List (Expr M)), xs.length ≤ N → (∀ x ∈ xs, x.size ≤ N) →
      ∀ ys : List (E M), List.Forall₂ (Answers hm t) xs ys →
      batch hm t xs = ys.map (coordinates (tower M).D) ∧ (∀ x ∈ xs, x.Safe N t) ∧
      batchCharge hm N t xs ≤ (N+2)^k := by
  obtain ⟨a,f⟩ := Digits.setup_poly
  obtain ⟨k,lim⟩ := ((Poly.linear.add (Poly.constant 2)).power a).add (Poly.linear.mul cap_poly)
  refine ⟨k,?_⟩
  intro M N t hm hn ht xs len small ys ok
  obtain ⟨eq,safe,paid⟩ := batch_le hm hn ht ok small
  have h := (f M).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) a)
  exact ⟨eq,safe,paid.trans ((Nat.add_le_add h (Nat.mul_le_mul_right _ len)).trans (lim N))⟩

end ThinMatmul.IntegralAlgebra.Modular.Expr
