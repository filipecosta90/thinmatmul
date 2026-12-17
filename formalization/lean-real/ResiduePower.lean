import ResiduePair
import InitialHeights

/-! An explicit expression of linear length for a cleared power.
The two-step recurrence uses the inverse law in the localized ring. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr
open IntegralLayers
open Fourier (J)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M : ℕ} (hm : 0 < M) (p : Part M)

def reciprocal : Expr M := .mul .inv (.int (M/p.size : ℕ))

def iterate (back : Bool) : ℕ → Fin p.size → Fin p.size → Expr M
  | 0,i,j => if i = j then .int 1 else .int 0
  | 1,i,j => if back then
      .mul (reciprocal p) (.rootPower p ((J i).val*j.val))
    else .rootPower p (i.val*j.val)
  | n+2,i,j => .mul (if back then reciprocal p else .int p.size) (iterate back n (J i) j)

def amplify (x : Expr M) : ℕ → Expr M
  | 0 => x
  | n+1 => .mul (amplify x n) (.int M)

def cleared (back : Bool) (n h : ℕ) (i j : Fin p.size) :=
  amplify (iterate p back n i j) h

theorem scalar_nat (a : ℕ) : (int (M:=M) a).eval hm = (a:K hm) := by
  rw [eval,(tower M).D.embed_nat,FourierPower.cast]

theorem reciprocal_eq : (reciprocal p).eval hm = unitPart hm p := by
  rw [reciprocal,eval,scalar_nat]
  rfl

theorem iterate_eq (back : Bool) (n : ℕ) (i j : Fin p.size) :
    (iterate p back n i j).eval hm =
      (if back then ((matrix hm p).power n).g else ((matrix hm p).power n).f)
        (Layer.delta j) i := by
  match n with
  | 0 =>
    have a : (int (M:=M) 1).eval hm = 1 := by
      rw [eval,(tower M).D.embed_one,(extension hm).h.one]
    have b : (int (M:=M) 0).eval hm = 0 := by
      rw [eval,(tower M).D.embed_zero,(extension hm).h.zero]
    cases back <;> change (iterate p _ 0 i j).eval hm = Layer.delta j i <;>
      rw [iterate,Layer.delta] <;> split <;> assumption
  | 1 =>
    have aux (k : Fin p.size) : (rootPower p (k.val*j.val)).eval hm =
        (matrix hm p).f (Layer.delta j) k := by
      rw [eval,IntegralLayers.map_pow]
      exact (forward_delta _ k j).symm
    cases back
    · exact aux i
    · change ((reciprocal p).mul (rootPower p ((J i).val*j.val))).eval hm =
        unitPart hm p * (matrix hm p).f (Layer.delta j) (J i)
      rw [eval,reciprocal_eq,aux]
      rfl
  | n+2 =>
    have ih := iterate_eq back n (J i) j
    cases back
    · change (iterate p false (n+2) i j).eval hm =
        (matrix hm p).f ((matrix hm p).f (((matrix hm p).power n).f (Layer.delta j))) i
      rw [iterate,eval,pair_up]
      simp only [Bool.false_eq_true,ite_false,scalar_nat] at ih ⊢
      rw [ih]
      rfl
    · simp only [ite_true] at ih ⊢
      rw [iterate,eval,reverse_pair,reverse_pair (matrix hm p) n,pair_down]
      simp only [ite_true,reciprocal_eq,ih]
      rfl

theorem amplify_eq (x : Expr M) (h : ℕ) :
    (amplify x h).eval hm = (M:K hm)^h * x.eval hm := by
  induction h with
  | zero => rw [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul];rfl
  | succ h ih =>
    rw [amplify,eval,ih,scalar_nat,Lean.Grind.Semiring.pow_succ]
    have swap {R : Type} [Lean.Grind.CommRing R] (a b c : R) : a*b*c = a*c*b := by
      rw [Lean.Grind.Semiring.mul_assoc,Lean.Grind.CommSemiring.mul_comm b,
        Lean.Grind.Semiring.mul_assoc]
    exact swap ((M:K hm)^h) (x.eval hm) (M:K hm)

theorem cleared_eq (back : Bool) {n h : ℕ} (le : n ≤ h) (i j : Fin p.size) :
    (cleared p back n h i j).eval hm =
      (extension hm).h.map (((lift hm p).entry back le i j).cleared) := by
  rw [cleared,amplify_eq,iterate_eq,clear]

end ThinMatmul.IntegralAlgebra.Modular.Expr
