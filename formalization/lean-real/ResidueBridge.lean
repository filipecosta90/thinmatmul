import ResidueAxis
import ResidueRoots
import TowerAll

/-! Evaluation against the numerator used by the sparse matrix reader.
No factorization, power table or coefficient vector is supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr
open BudgetTransfer.AlgebraDots (coordinates)
open IntegralLayers (Lift Coeff)
open PackedFourier.X (Clears)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M h n : ℕ} (hm : 0 < M) (p : Part M)

theorem agree (x : K hm) (ok : Clears (extension hm).h (M:E M) h x)
    (y : Coeff (extension hm).h (M:E M) h) (e : y.raw = x) :
    (Initial.Replay.recover x ok).cleared = y.cleared := by
  apply (extension hm).inj
  rw [Coeff.eq,y.eq,e]
  rfl

theorem clear_size (back : Bool) (le : n ≤ h) (i j : Fin p.size) (pos : 0 < M) :
    (cleared p back n h i j).size ≤ axisSize M h := by
  have s := (size_amplify (iterate p back n i j) h).trans
    (Nat.add_le_add_right ((size_iterate pos p back n i j).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 1))) _)
  unfold cleared axisSize
  omega

def term (back : Bool) (n : ℕ) (i j : Fin p.size) :=
  (if back then ((matrix hm p).power n).g else ((matrix hm p).power n).f) (Layer.delta j) i

theorem power_entry :
    ∃ k : ℕ, ∀ {M n h : ℕ} (hm : 0 < M) (p : Part M) (back : Bool)
      (_le : n ≤ h) (i j : Fin p.size)
      (ok : Clears (extension hm).h (M:E M) h (term hm p back n i j)),
      let e := cleared p back n h i j
      let t := M*(3*h)
      let N := axisSize M h
      solve hm t e = coordinates (tower M).D
        (Initial.Replay.recover (term hm p back n i j) ok).cleared ∧
      e.Safe N t ∧ solveCharge hm N t e ≤ (N+2)^k := by
  obtain ⟨k,g⟩ := solve_polynomial
  refine ⟨k,?_⟩
  intro M n h hm p back le i j ok
  dsimp only
  rw [agree hm _ ok ((lift hm p).entry back le i j) (Lift.entry_raw ..)]
  exact g hm (by unfold axisSize;omega) (by unfold axisSize;omega)
    _ (clear_size p back le i j hm) _ (cleared_eq hm p back le i j)
    (cleared_bits hm Nat.lt_two_pow_self.le p back le i j)

theorem forward_entry :
    ∃ k : ℕ, ∀ {M C : ℕ} (hm : 0 < M) (w : ℕ) (ps : List (Part M)) (j i : Fin C),
      let N := M + ps.length*(C*C+2)+1
      let e := fourier w ps j i
      solve hm 0 e = coordinates (tower M).D (RootSteps.forward C w (RootSteps.combined ps) j i) ∧
      e.Safe N 0 ∧ solveCharge hm N 0 e ≤ (N+2)^k := by
  obtain ⟨k,g⟩ := solve_polynomial
  refine ⟨k,?_⟩
  intro M C hm w ps j i
  have cap := fourier_size w ps j i
  exact g hm (by omega) (Nat.zero_le _) _ (by omega) _ (fourier_eq hm w ps j i)
    (RootSteps.forward_height C w ps j i)

end ThinMatmul.IntegralAlgebra.Modular.Expr
