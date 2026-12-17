import TiltMeshGrid
import TiltFirst
import CatalogErase
import CatalogTable

/-! A change of aspect affects only the proofs and declared cost.
The lookup returns the same program for every query, including rejected ones. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5100
namespace ThinMatmul.BudgetTransfer
open Real ShortListScale
variable {n q M L t u v : ℕ} {A B ρ σ : ℝ} {j : Fin (n+1)} {F : Formula}

end ThinMatmul.BudgetTransfer

namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale
variable {n M L d : ℕ} {A B ρ σ : ℝ} {j : Fin (n+1)}

@[macro_inline] def Reader.adjust (g : Reader n L σ A) (hn : 0 < n)
    (near : |σ-ρ| ≤ 1/n) (hl : 0 ≤ ρ) (hu : ρ ≤ 1) (sl : 0 ≤ σ) (su : σ ≤ 1)
    (hA : A+2 ≤ B) : Reader n L ρ B :=
  fun q h => (Grid.shift (g q h) hn near hl hu sl su).relax hA

theorem extend_shift (g : Reader n L σ A) (hn : 0 < n)
    (near : |σ-ρ| ≤ 1/n) (hl : 0 ≤ ρ) (hu : ρ ≤ 1) (sl : 0 ≤ σ) (su : σ ≤ 1)
    (hA : A+2 ≤ B) (t : Runtime d) :
    extend (Reader.adjust g hn near hl hu sl su hA) t = extend g t := rfl

theorem extend_more (g : Reader n L σ A) (hn : 0 < n)
    (near : |σ-ρ| ≤ 1/n) (hl : 0 ≤ ρ) (hu : ρ ≤ 1) (sl : 0 ≤ σ) (su : σ ≤ 1)
    (hA : A+2 ≤ B) (t : Book L ρ B d) :
    extend g t.run = (Book.more n (Reader.adjust g hn near hl hu sl su hA) t).run := by
  funext a b xs
  cases xs with
  | nil => rw [Book.run]; rfl
  | cons e l =>
    rcases e with ⟨q,u,v,h,w⟩
    rw [Book.run]
    rfl

namespace Guarded.First

@[macro_inline] def adjust (get : Lookup n M L (Grid.point n j) A)
    (hn : 0 < n) (hM : M^2 ≤ n)
    (hl : 0 ≤ ρ) (hu : ρ ≤ 1) (near : |Grid.point n j-ρ| ≤ 1/n)
    (hA : A+6 ≤ B) : Lookup n M L ρ B :=
  fun q h => ((get q h).shift hn hM hl hu near).relax hA

theorem run_shift (get : Lookup n M L (Grid.point n j) A)
    (hn : 0 < n) (hM : M^2 ≤ n)
    (hl : 0 ≤ ρ) (hu : ρ ≤ 1) (near : |Grid.point n j-ρ| ≤ 1/n)
    (hA : A+6 ≤ B) (t : Runtime d) :
    run (adjust get hn hM hl hu near hA) t = run get t := rfl

end Guarded.First
end ThinMatmul.Cascade.Compile

namespace ThinMatmul.BudgetTransfer
end ThinMatmul.BudgetTransfer
