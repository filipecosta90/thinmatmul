import ResidueIdentity
import TowerModVector

/-! All intermediate coordinates are reduced modulo M*B+1.
The table of basis products is shared by every multiplication. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr
open Fourier (rank)
open SmoothOrders (orders)
open BudgetTransfer.AlgebraDots
open Residue
variable {M : ℕ}

abbrev arity (M : ℕ) := rank (orders M)

def run (B : ℕ) (T : Table (arity M)) : Expr M → Row (arity M)
  | .int a => scalar _ (M*B+1) a
  | .inv => scalar _ (M*B+1) (-(B:ℤ))
  | .rootPower p e =>
    let u := Digits.vector (orders M) p e
    save fun i => u i % ((M*B+1:ℕ):ℤ)
  | .neg a => minus (M*B+1) (a.run B T)
  | .add a b => plus (M*B+1) (a.run B T) (b.run B T)
  | .mul a b => times (M*B+1) T (a.run B T) (b.run B T)

def reduced (B : ℕ) (x : Expr M) := x.run B (Digits.table (orders M))

theorem value (B : ℕ) (x : Expr M) :
    x.reduced B = encode (M*B+1) (x.replaceInv B) := by
  unfold reduced
  induction x with
  | int a => exact scalar_eq M _ _
  | inv => exact scalar_eq M _ _
  | rootPower p e => exact root_eq _ p e
  | neg x hx => rw [run,replaceInv,hx,minus_eq]
  | add x y hx hy => rw [run,replaceInv,hx,hy,plus_eq]
  | mul x y hx hy => rw [run,replaceInv,hx,hy,times_eq]

theorem limited (B : ℕ) (x : Expr M) (i : Fin (arity M)) :
    0 ≤ x.reduced B i ∧ x.reduced B i < ((M*B+1:ℕ):ℤ) := by
  rw [value]
  exact bounded (Nat.succ_pos _) _ i

def decode (B : ℕ) (x : Expr M) : Row (arity M) :=
  let u := x.reduced B
  save fun i => signed (M*B+1) (u i)

theorem decode_eq (hm : 0 < M) (B : ℕ) (x : Expr M) (y : E M)
    (ok : x.eval hm = (extension hm).h.map y)
    (small : ∀ i, 2*((tower M).D.coord i y).natAbs < M*B+1) :
    x.decode B = coordinates (tower M).D y := by
  have h := x.substitute hm B
  rw [ok] at h
  funext i
  simp only [decode,save_eq,value,encode,coordinates,coord_rep]
  have a := h.recover i (small i)
  simpa only [signed,Int.emod_emod] using a

end ThinMatmul.IntegralAlgebra.Modular.Expr
