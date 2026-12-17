import StraightCatalogBatch
import FiniteBook

/-! A positive tilt changes the row allowance in the first network.
Both the (wideLimits n q I x y M C)ézout combination and the integer projection operate on
the networks supplied by the prime compilers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders SingleRun IntegralPlain
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q I x y k M C L : ℕ} {A ρ : ℝ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def Funded.forTilt (m : choices n → ℕ)
    (sources : ∀ j, Emitted (wideLimits n q I x y M C) I x y k (m j) q)
    (size : ∀ j, 0 < m j ∧ m j ≤ dim n)
    (one : ∑ j, ((m j ^ (sources j).1.exponent : ℕ):ℤ)*weights m (fun j => (sources j).1) j = 1)
    (small : ∀ j, (weights m (fun i => (sources i).1) j).natAbs ≤ 2^bezoutBits n (wideLimits n q I x y M C)) :
    Funded (wideLimits n q I x y M C) n q I x y k := by
  let S := fun j => (sources j).1
  have ok := IntegralPlain.compile m S size (weights m S) one small
  let W := Select.coefficients m (fun j => (S j).exponent)
  let J (j : choices n) : Piece (Target I x y k) :=
    let r := Fourier.rank (orders (m j))
    ⟨(S j).products*(r*r),(S j).extra*r,(S j).list.project (IntegralAlgebra.tower (m j)).D,
      (((m j)^(S j).exponent : ℕ):ℤ),W j,
      (S j).list.projection (IntegralAlgebra.tower (m j)).D (S j).multiple⟩
  refine ⟨(indices n).map J,ok,?_⟩
  intro u v room
  let N := fun j => ((sources j).2 u v room).1
  have good : ∀ j, (S j).Good (N j) := fun j => ((sources j).2 u v room).2
  refine ⟨BatchBuilder.plainMap J
    (fun j => BatchBuilder.project (IntegralAlgebra.tower (m j)).D (N j)) (indices n),?_⟩
  have len : (indices n).length = (choices n).card := by simp [indices]
  have h := Source.fuse_spec m S (weights m S) N (indices n) size small good
  simp only [len] at h
  exact h


structure Tilting (n q M L : ℕ) (ρ A : ℝ) where
  F : Formula
  valid : IntegralFamily n q M L ρ A F
  batch : ∀ u v, q ≤ u*v → {G : Batch F.list u v //
    Plain G.first.gates ∧ Plain G.right.gates ∧ Plain G.decode.gates ∧
    (G.first.cost:ℝ) ≤ (u:ℝ)*v*area F.I F.x F.y*wideFactor n q M A ∧
    (G.right.cost:ℝ)+G.decode.cost ≤ area F.I F.x F.y*factor A q}

def Realized.tilting (r : Realized n q L ρ A) : Tilting n q 0 L ρ A :=
  ⟨r.F,r.valid,r.batch⟩

theorem wide_factor_le (h : finalCost C + wideAllowance C ≤ A) :
    factor (finalCost C) (Φ n) * tiltMultiplier n q M C ≤ wideFactor n q M A := by
  have g : 0 ≤ finalCost C := by
    have e := final_large C
    linarith [Nat.cast_nonneg (α:=ℝ) C]
  unfold factor tiltMultiplier wideFactor
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have sm : 0 ≤ (M:ℝ)*(q:ℝ)/n := by positivity
  linarith only [mul_nonneg g sm,mul_le_mul_of_nonneg_right h
    (add_nonneg (Nat.cast_nonneg (Φ n)) sm)]

end ThinMatmul.BudgetTransfer
