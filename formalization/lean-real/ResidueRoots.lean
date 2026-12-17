import ResidueFinish
import IntegralRootSteps

/-! In the forward transform of each vector bank, the exponent is
computed once, then used for every prime-power root. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr
open RootSteps
open BudgetTransfer.AlgebraDots (coordinates)
variable {M C : ℕ}

def powers (e : ℕ) : List (Part M) → Expr M
  | [] => .int 1
  | p::ps => .mul (.rootPower p e) (powers e ps)

theorem powers_eq (hm : 0 < M) (e : ℕ) (ps : List (Part M)) :
    (powers e ps).eval hm = (extension hm).h.map (combined ps ^ e) := by
  induction ps with
  | nil =>
    rw [powers,eval,combined,(tower M).D.embed_one]
    congr 1
    induction e with
    | zero => rw [Lean.Grind.Semiring.pow_zero]
    | succ e ih => rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.mul_one,← ih]
  | cons p ps ih =>
    have law (a b : E M) (d : ℕ) : (a*b)^d = a^d*b^d := by
      induction d with
      | zero => simp only [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
      | succ d h =>
        simp only [Lean.Grind.Semiring.pow_succ,h]
        grind
    rw [powers,eval,eval,ih,combined,law,(extension hm).h.mul]
    rfl

theorem powers_size (e : ℕ) (ps : List (Part M)) :
    (powers e ps).size = ps.length * (e.log2+2)+1 := by
  induction ps with
  | nil => simp [powers,size]
  | cons p ps ih => rw [powers,size,size,ih,List.length_cons,Nat.succ_mul];omega

def fourier (w : ℕ) (ps : List (Part M)) (j i : Fin C) : Expr M :=
  if j.val < w then powers (j.val*i.val) ps else .int 0

theorem fourier_eq (hm : 0 < M) (w : ℕ) (ps : List (Part M)) (j i : Fin C) :
    (fourier w ps j i).eval hm = (extension hm).h.map (forward C w (combined ps) j i) := by
  unfold fourier forward
  split
  · exact powers_eq hm _ _
  · rw [eval,(tower M).D.embed_zero]

theorem fourier_size (w : ℕ) (ps : List (Part M)) (j i : Fin C) :
    (fourier w ps j i).size ≤ ps.length*(C*C+2)+1 := by
  unfold fourier
  split
  · rw [powers_size]
    have e := (Nat.log2_le_self _).trans (Nat.mul_le_mul j.isLt.le i.isLt.le)
    gcongr
  · simp [size]

theorem vector_entry (hm : 0 < M) (w : ℕ) (ps : List (Part M)) (j i : Fin C) :
    let N := M + ps.length*(C*C+2)+1
    let p := fourier w ps j i
    p.decode 2 = coordinates (tower M).D (forward C w (combined ps) j i) ∧
      p.Safe N 0 ∧ p.total N 0 ≤ cap N := by
  have s := fourier_size w ps j i
  exact recover hm (by omega) (Nat.zero_le _) _ (by omega) _ (fourier_eq hm w ps j i)
    (forward_height C w ps j i)

end ThinMatmul.IntegralAlgebra.Modular.Expr
