import PowerPositive
import StraightSourceDebitProject

/-! Uniform bound on the integers appearing in structural register names. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralAlgebra IntegralPlain SmoothOrders
open Cascade.Compile (Poly)
variable {I x y k m n d C q t u v N D : ℕ}

def rankBound (C D N : ℕ) := N^(D+(D+D)+(3*C+2))

def regBound (C D N : ℕ) := 2 + 2304*N + N^D +
    N^(D+(D+D)+4*C+1) + 2*rankBound C D N + 6*N^(sourceDegree D C)

theorem regBound_poly (C D : ℕ) : Poly (regBound C D) :=
  let p := Poly.linear
  (((((Poly.constant 2).add ((Poly.constant 2304).mul p)).add (p.power D)).add
    (p.power _)).add ((Poly.constant 2).mul (p.power _))).add ((Poly.constant 6).mul (p.power _))

theorem Data.reg_guard (a : Data I x y k m) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Valid n d C) (room : 2^(n*q) ≤ N)
    (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (su : a.u ≤ regBound C D N) (sv : a.v ≤ regBound C D N) :
    let B := regBound C D N
    2 ≤ B ∧ I^t ≤ B ∧ x^t ≤ B ∧ y^t ≤ B ∧ k^t ≤ B ∧ u ≤ B ∧ v ≤ B ∧
    a.r^t ≤ B ∧ a.s ≤ B ∧ a.u ≤ B ∧ a.v ≤ B ∧ 2304*t ≤ B ∧
    (a.sourceCode hn hc p s size h).1.products ≤ B := by
  obtain ⟨sm,ht,_⟩ := guarded_power p room
  have rank : a.r^t ≤ rankBound C D N := a.ranks h p s sm sizes
  have slots : a.s ≤ N^(D+(D+D)+4*C+1) := by
    have slots := (Nat.le_self_pow p.positive.2.1.ne' _).trans (a.slots_room h p sm sizes)
    simpa only [layout,Schedule.size_fin] using
      (FixedTests.fits a.layout.slots).trans slots
  have prod : (a.sourceCode hn hc p s size h).1.products ≤ 6*N^(sourceDegree D C) := by
    refine (a.sourceCode hn hc p s size h).1.terms.trans ?_
    have lim := source_bound I x y C p sm hu hv sizes
    let F := limits n q (I^t) (x^t) (y^t) (overhead C)
    change F.right ≤ _
    apply le_trans _ lim
    unfold F
    omega
  have fit := Nat.pow_le_pow_left (le_min_iff.mp s.fits).1 t
  dsimp only
  unfold regBound at *
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    su,sv,by omega,by omega⟩

end ThinMatmul.BudgetTransfer.Flat
