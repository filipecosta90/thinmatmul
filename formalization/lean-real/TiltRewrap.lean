import FullShelf
import TiltFirst

/-! The two zero-tilt steps only construct the depth requested by
the current trial. Shape labels occur exclusively in the proof. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun IntegralPlain RunLoans
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q C d t L : ℕ} {ρ : ℝ}

@[macro_inline] def Entry.rewrap (D : Entry n) (h : D.Valid d C L ρ) (hn : 513 ≤ n) (hk : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (p : WideList.Parameters n (Φ n) q t d)
    (g : IntegerCode n q (D.I^t) (D.x^t) (D.y^t) (D.k^t) (finalCost C)) :
    Realized n q L ρ (catalogCost L C) := by
  let F : Formula := ⟨D.I^t,D.x^t,D.y^t,D.k^t,g.r,g.e,g.list⟩
  have large : finalCost C ≤ catalogCost L C := le_max_right _ _
  have ha : 6*(L:ℝ)+4 ≤ catalogCost L C := le_max_left _ _
  have up := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) q)
  refine ⟨F,⟨g.valid,?_,?_,?_,?_,?_,list_small g.cost large⟩,?_⟩
  · exact ⟨pow_pos h.fits.copies _,pow_pos h.fits.nonempty _,le_min
      (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).1 _)
      (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).2 _)⟩
  · obtain ⟨a,_,count,_⟩ := h.origin
    have e := tilt_copies (by simp) hn hk p a
    simp only [F,count,Nat.cast_pow]
    exact e.2.2.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) L]) (by positivity))
  · obtain ⟨a,dims,_,rows,_⟩ := h.origin
    simp only [F,rows]
    exact (dims.asymmetric lo hi (by simp) hn p).1.trans up
  · obtain ⟨a,dims,_,_,cols,_⟩ := h.origin
    simp only [F,cols]
    exact (dims.asymmetric lo hi (by simp) hn p).2.1.trans up
  · obtain ⟨a,dims,_,_,_,width,_⟩ := h.origin
    simp only [F,width]
    exact (dims.asymmetric lo hi (by simp) hn p).2.2.trans up
  · intro u v room
    let selected := g.batch u v room
    refine ⟨selected.val,?_⟩
    obtain ⟨r,s,z,left,right⟩ := selected.property
    refine ⟨r,s,z,?_,right.trans (mul_le_mul_of_nonneg_left (raise_cost large _) area_pos)⟩
    rw [wide_zero]
    exact left.trans (mul_le_mul_of_nonneg_left (raise_cost large _)
      (mul_nonneg (by positivity) area_pos))

end ThinMatmul.BudgetTransfer.Flat
