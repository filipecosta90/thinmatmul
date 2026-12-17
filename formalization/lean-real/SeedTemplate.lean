import GuardedPageShared
import IntegerChoiceWitness
import CatalogGrid

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun RunLoans IntegerChoice
variable {n d N L C : ℕ}

structure Header (n : ℕ) where
  I : ℕ
  x : ℕ
  y : ℕ
  k : ℕ
  moduli : Table (primes n).size ℕ

def Entry.header (p : Entry n) : Header n :=
  ⟨p.I,p.x,p.y,p.k,record (primes n) p.modulus⟩

def script (hn : 513 ≤ n) (d : ℕ) (j : Fin (n+1)) : Three n d 0 :=
  Adaptive.traces hn d (Adaptive.zero (binary j n n))

def repay {s M : ℕ} (T : Trace s n M) (i : Fin 3) (v : ℕ) :=
  (mesh n).reverse.foldl (fun w g =>
    w / RunLoans.size 29 n s * max 1 (settled T i g * RunLoans.dot n (T.group g) i)) v

theorem repay_eq {s M : ℕ} (T : Trace s n M) (i : Fin 3) (v : ℕ) :
    repay T i v = close (RunLoans.size 29 n s) v (receipts T i) := by
  unfold repay receipts
  generalize (mesh n).reverse = l
  induction l generalizing v with
  | nil => rfl
  | cons g l ih => rw [List.foldl_cons,List.map_cons,close,ih];rfl

def sideLength {M : ℕ} (L : ℕ) (a : Three n d M) (i : Fin 3) :=
  repay a.c i (repay a.b i (repay a.a i (2^(L*d))))

theorem side_eq {M : ℕ} (L : ℕ) (a : Three n d M) (i : Fin 3) :
    sideLength L a i = final L a i := by
  rw [sideLength,repay_eq,repay_eq,repay_eq];rfl

def metadata (hn : 513 ≤ n) (d L : ℕ) (j : Fin (n+1)) : Header n :=
  let a := script hn d j
  ⟨actualCopies L a, sideLength L a 1,sideLength L a 2,sideLength L a 0,record (primes n) (IntegralPlain.chosen a)⟩

end ThinMatmul.BudgetTransfer.Flat
