import WindowRows
import ResidueEval

/-! Compile a complete reader page by evaluating its entry expressions
modulo m·2^(B+1)+1. The basis-product table is constant across the page.
The expression price includes signed output, and the second charge is
for placing the two mixed-radix indices and constructing that expression. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxRecDepth 5200
set_option maxHeartbeats 1250000
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch Modular BudgetTransfer.AlgebraDots
open SmoothOrders (orders)
variable {m B P u v : ℕ} {X Y : Type} {hm : 0 < m}

abbrev Numbers (m : ℕ) := List (List (Row (Expr.arity m)))

def Page.coordinates (a : Page m) : Numbers m :=
  a.rows.map fun r => r.map (BudgetTransfer.AlgebraDots.coordinates (tower m).D)

def decodeWith (B : ℕ) (T : Table (Expr.arity m)) (e : Expr m) : Row (Expr.arity m) :=
  let a := e.run (2^(B+1)) T
  save fun i => Residue.signed (m*2^(B+1)+1) (a i)

theorem value_eq (a : K hm) (h : Bound (2^B) a) (e : Expr m) (ok : e.eval hm = a) :
    decodeWith B (Digits.table (orders m)) e = coordinates (tower m).D (integral hm a) := by
  have y := lift h
  apply Expr.decode_eq hm (2^(B+1)) e _ (ok.trans y.1.symm)
  intro i
  exact Nat.lt_succ_of_le ((Nat.mul_le_mul_left 2 (y.2 i)).trans
    ((pow_succ' (2:ℕ) B).symm.le.trans (Nat.le_mul_of_pos_left _ hm)))

variable (x : X ≃ Fin u) (y : Y ≃ Fin v)

def decodeRecord (B : ℕ) (x : X ≃ Fin u) (y : Y ≃ Fin v) (p : Y → X → Expr m) : Numbers m :=
  let T := Digits.table (orders m)
  List.ofFn fun i => List.ofFn fun j => decodeWith B T (p (y.symm j) (x.symm i))

theorem decodeRecord_eq (F : Y → X → K hm) (h : ∀ i j, Bound (2^B) (F i j))
    (p : Y → X → Expr m) (ok : ∀ i j, (p i j).eval hm = F i j) :
    decodeRecord B x y p = (record x y F).coordinates := by
  simp only [decodeRecord,Page.coordinates,record,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  exact value_eq _ (h _ _) _ (ok _ _)

def rebuild (B : ℕ) (x : X ≃ Fin u) (y : Y ≃ Fin v) (p : Y → X → Expr m) : Page m :=
  ⟨v,(decodeRecord B x y p).map fun r => r.map (Modular.restore m)⟩

theorem record_exact (F : Y → X → K hm) (h : ∀ i j, Bound (2^B) (F i j))
    (p : Y → X → Expr m) (ok : ∀ i j, (p i j).eval hm = F i j) :
    rebuild B x y p = record x y F := by
  have co (a : E m) : Modular.restore m (coordinates (tower m).D a) = a :=
    (tower m).D.expand a
  simp only [rebuild,decodeRecord_eq x y F h p ok,Page.coordinates,
    Function.comp_def,co,record,List.map_ofFn]

def measure (B : ℕ) (x : X ≃ Fin u) (y : Y ≃ Fin v) (p : Y → X → Expr m)
    (price : Expr m → ℕ) (placement : Fin v → Fin u → ℕ) :=
  let T := Digits.table (orders m)
  let rows := List.ofFn fun i => List.ofFn fun j =>
    let e := p (y.symm j) (x.symm i)
    (decodeWith B T e, price e + placement j i + 12)
  (rows.map (List.map Prod.fst),
    (rows.map (fun r => (r.map Prod.snd).sum + 8)).sum+8)

theorem measure_eq (F : Y → X → K hm) (h : ∀ i j, Bound (2^B) (F i j))
    (p : Y → X → Expr m) (ok : ∀ i j, (p i j).eval hm = F i j)
    (price : Expr m → ℕ) (placement : Fin v → Fin u → ℕ) :
    (measure B x y p price placement).1 = (record x y F).coordinates := by
  rw [← decodeRecord_eq x y F h p ok]
  simp only [measure,decodeRecord,List.map_ofFn,Function.comp_def]

private theorem sum_bound {A : Type} (xs : List A) (f : A → ℕ)
    (cap : ∀ z ∈ xs, f z ≤ P) : (xs.map f).sum ≤ xs.length*P := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,add_comm]
    exact Nat.add_le_add (ih (fun y hy => cap _ (List.mem_cons_of_mem _ hy)))
      (cap x List.mem_cons_self)

theorem bill_cap (B : ℕ) (p : Y → X → Expr m)
    (price : Expr m → ℕ) (placement : Fin v → Fin u → ℕ)
    (hp : ∀ j i, price (p j i) ≤ P) (hs : ∀ j i, placement j i ≤ P) :
    (measure B x y p price placement).2 ≤ (u+1)*(v+1)*(2*P+12) := by
  dsimp only [measure]
  refine (Nat.add_le_add_right (sum_bound _ _ (P:=v*(2*P+12)+8) ?_) 8).trans ?_
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    refine Nat.add_le_add_right ((sum_bound _ _ (P:=2*P+12) ?_).trans ?_) _
    · intro z hz
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
      dsimp only
      have := hp (y.symm j) (x.symm i)
      have := hs j i
      omega
    rw [List.length_ofFn]
  rw [List.length_ofFn]
  simp only [add_mul,mul_add,one_mul,mul_one,mul_assoc]
  omega

end ThinMatmul.IntegralAlgebra.Recover
