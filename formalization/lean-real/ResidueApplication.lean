import ResidueLight
import PrintShort

/-! Each entry of the rows actually emitted for the two types of
short X programs admits a bounded modular evaluation.  This also
covers the leading wire of a row with no off-diagonal entries. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6300
namespace ThinMatmul.IntegralAlgebra.Modular.Expr
open BudgetTransfer.AlgebraDots (coordinates)
open SmoothOrders (needed lengthAt Reserved)
open Layer IntegralLayers Initial Initial.Replay
open PackedFourier.X (ClearRow)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M h P : ℕ} {hm : 0 < M} {S : Type}

def Priced (hm : 0 < M) (k h : ℕ) (y : E M) : Prop :=
  let N := axisSize M h + 1
  let t := M*(3*h)
  ∃ e : Expr M, e.size ≤ N ∧ solve hm t e = coordinates (tower M).D y ∧
    e.Safe N t ∧ solveCharge hm N t e ≤ (N+2)^k

def PricedRow (hm : 0 < M) (k h : ℕ)
    (r : Row (Coeff (extension hm).h (M:E M) h) S P) : Prop :=
  ∀ a ∈ r.main :: r.extra, Priced hm k h a.2.cleared

theorem short_rows :
    ∃ k : ℕ, ∀ {M h P : ℕ} {hm : 0 < M} {S : Type} {r : Row (K hm) S P}
      (v : ClearRow (extension hm).h (M:E M) h r), LightRow hm h r →
        PricedRow hm k h (atRow r v) := by
  obtain ⟨k,g⟩ := solve_polynomial
  refine ⟨k,?_⟩
  intro M h P hm S r v a
  have get {x : K hm} (l : Light hm h x) (ok : PackedFourier.X.Clears
      (extension hm).h (M:E M) h x) : Priced hm k h (Initial.Replay.recover x ok).cleared := by
    obtain ⟨e,sz,b,c⟩ := answers l ok
    exact ⟨e,sz,g hm (by unfold axisSize;omega) (by unfold axisSize;omega) e sz _ b c⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact get a.1 v.1
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    exact get (a.2 x.val x.property) (v.2 x.val x.property)

theorem packet_rows :
    ∃ k : ℕ, ∀ {M n H p : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
      (R : Reserved n H (lengthAt n gs) p M W) (t : ℕ)
      (g) (hg : g ∈ Program.steps (packet R t)) (i),
      PricedRow R.1 k (radius n) (atRow (g i) (Initial.Replay.clear R t g hg i)) := by
  obtain ⟨k,b⟩ := short_rows
  refine ⟨k,?_⟩
  intro M n H p gs W R t g hg i
  apply b
  rw [← steps_eq (packet_eq R t)] at hg
  exact Initial.program _ _ _ _ (controls R t) g hg i

open ColumnX
theorem column_rows :
    ∃ k : ℕ, ∀ {M n : ℕ} {hm : 0 < M} (l : List (Axis hm))
      (a : Decisions l) (q : Good n l) (g) (hg : g ∈ Program.steps (short l a q)) (i),
      PricedRow hm k (radius n) (atRow (g i) (short_clear l a q g hg i)) := by
  obtain ⟨k,b⟩ := short_rows
  refine ⟨k,?_⟩
  intro M n hm l a q g hg i
  apply b
  rw [← steps_eq (short_eq l a q)] at hg
  exact Initial.program _ _ _ _ (ColumnX.controlled l q) g hg i

end ThinMatmul.IntegralAlgebra.Modular.Expr
