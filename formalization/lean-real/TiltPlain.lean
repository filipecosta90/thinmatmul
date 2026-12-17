import TiltRewrap

/-! The two zero-tilt steps only construct the depth requested by
the current trial. Shape labels occur exclusively in the proof. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun IntegralPlain RunLoans
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q C d t L : ℕ} {ρ : ℝ}

@[macro_inline] def Entry.buildAny (D : Entry n) (h : D.Valid d C L ρ) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (p : WideList.Parameters n (Φ n) q t d) :
    Realized n q L ρ (catalogCost L C) := by
  exact D.rewrap h hn hk lo hi p (actual D ⟨ρ,h⟩ hn hc p)

def Paid.plainReader (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t) :
    Cascade.Compile.Reader n L (Grid.point n j.val) (catalogCost L (scaleCost L)) := by
  intro q hq
  let D := Book.select h.large q hq
  let a := metadata h.large D.val.val L j.val
  let g := fun i => (h.item hl j D i).val.compact
  have v : (a.fill g).Valid D.val.val (scaleCost L) L (Grid.point n j.val) :=
    Header.filled _ ((h.ready hl).choose_spec.2.2 j.val j.property _ D.property
      (Nat.le_of_lt_succ D.val.isLt)).1 _ (fun i => Data.compact_valid _ (h.item hl j D i).property)
  have lo : 0 ≤ Grid.point n j.val := by unfold Grid.point;positivity
  have hi : Grid.point n j.val ≤ 1 := by
    have hn := h.large
    unfold Grid.point
    apply (div_le_iff₀ (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega))).mpr
    rw [one_mul]
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ j.val.isLt)
  exact (a.fill g).buildAny v h.large h.time (by omega) lo hi
    (t:=ScanCost.cutoff q (n^5)) (parameters h.large hq)

end ThinMatmul.BudgetTransfer.Flat
