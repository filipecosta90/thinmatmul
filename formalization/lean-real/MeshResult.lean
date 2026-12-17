import MeshDimensionsPaid
import MeshColumns
import MeshFee
import MeshScan

/-! From integer dimensions to the physical tape for general shapes.
Both the prices of records discarded by the parser and those of the
surviving scripts are supplied here. -/
set_option exponentiation.threshold 1024
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale
open Splits.Mesh (Guard makeSize emit)
open ShortListScale (Φ)
open Population (r ell)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
variable {a b c n d i j k M B : ℕ} {s : Size}
open Splits.Mesh (accept accept_iff)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

open Real Filter

def checking (T : Tariff) : ParserCharge :=
  ⟨scanFee T,scanDegree T.degree,fun {_ _ _ _ _} h a b c => scan_bound T h a b c⟩

theorem clock :
    ∃ T : Tariff, Measured T ∧
      (∀ a b c : ℕ, 0<a → 0<b → 0<c →
        charge (checking T) T a b c ≤ (a*c+b+2)^power (checking T) T) ∧
      (∃ D : ℝ, 1 ≤ D ∧ ∀ a b c : ℕ, 0<a → 0<b → 0<c →
        ∃ s : Size, [logb 2 a,logb 2 b,logb 2 c].Perm [s.a,s.b,s.c] ∧
          ((build a b c).P.work:ℝ) ≤ 2^(s.x + D*(1+s.err))) ∧
      (∀ R : ℝ, 1 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ x : ℝ in atTop,
        ∀ s : Size, s.a+s.b ≤ R → ∀ p q y : ℝ, [p,q,y].Perm [s.a,s.b,s.c] →
          Paid (checking T) T p q y x (s.x+L*(logb 2 x/x)^(2/5:ℝ))) ∧
      (∀ H : ℝ, 1/2 ≤ H → ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ x : ℝ in atTop,
        ∀ β : ℝ, 1/2 ≤ β → β ≤ H →
          Paid (checking T) T 1 1 β x (1+β+1/(4*β)+L*(logb 2 x/x)^(2/5:ℝ))) := by
  obtain ⟨T,hT⟩ := billing (C:=150001) (@Issued)
  exact ⟨T,hT,fun _ _ _ => affordable (checking T) T,integer_sides T,
    fun _ => time (checking T) T,fun _ => columns (checking T) T⟩

end ThinMatmul.Aspect.Mesh
