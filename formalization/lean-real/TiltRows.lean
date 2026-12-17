import TiltPacked
import RouteChoice

/-! The replay and its two companion programs use the same tilted clock. -/
namespace ThinMatmul.LiveChart
open IntegralAlgebra ChainRows.Prefix.Machine
open PackedBranch PackedBranch.Parallel
open BudgetTransfer (AdaptiveRows AdaptiveConstruction)
open scoped Classical
noncomputable section

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem rows {L C : ℕ} (h : RoutedBlocks) (hk : 184801 ≤ L) (hc : 220 ≤ C)
    (large : 2*(36*1001+120100)+8 ≤ C/2) :
    AdaptiveRows L C := by
  intro n d hn z a paid hd hu
  obtain ⟨v,good⟩ := LiveCap.live_path hn hd hu z
  let b : BudgetTransfer.Packed L a false := ⟨v,hk,paid,by simp⟩
  refine ⟨b,?_⟩
  intro p m w R small order
  let pick : Flow.Crop.Selector (K R.1) := select R.1 n d
  have x : b.Windows R (Flow.Crop.reader pick) := by
    apply LiveCap.timed_windows (z:=z) (hn:=hn) b good R
    intro s bs U W g _ I _ _ hi jobs F G x V q ok u _ mark
    have hp : 0 < ChainRows.quotient n I bs := by
      unfold ChainRows.quotient
      rw [Body.wiresOf,PackedDigit.cross_length,PackedRestriction.tags_length,PackedRestriction.wire_count]
      unfold SingleRun.issued at hi
      exact Nat.pos_of_mul_pos_left hi
    exact active _ hp _ ok (h R.1 z q u mark)
  have y : b.Companions R small (Flow.Crop.reader pick) 1001 := b.cropped_vectors R small pick le_rfl (bounded R.1 n d)
  obtain ⟨load⟩ := b.window_loaders R small _ order le_rfl large x y
  exact ⟨_,load.readers hc⟩

set_option maxRecDepth 6000 in
theorem build {ρ : ℝ} (h : RoutedBlocks) (h₀ : 0 < ρ) (h₁ : ρ ≤ 1/2) (L : ℕ) (hk : 184921 ≤ L) :
    ∃ C : ℕ, 2*(7*L+10267+2) ≤ C ∧ AdaptiveConstruction ρ L C := by
  let C := 2*(7*L+10267+2) + 2*(2*(36*1001+120100)+8)
  have hc : 2*(7*L+10267+2) ≤ C := Nat.le_add_right _ _
  refine ⟨C,hc,BudgetTransfer.build_adaptive h₀ h₁ hk hc (rows h ?_ ?_ ?_)⟩
  · exact le_trans (by decide) hk
  · exact le_trans (by decide : 220 ≤ 2*(2*(36*1001+120100)+8)) (Nat.le_add_left ..)
  · rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), Nat.mul_comm]
    exact Nat.le_add_left ..

end
end ThinMatmul.LiveChart
