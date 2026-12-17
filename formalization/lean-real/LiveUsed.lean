import LiveEnd
import TiltRows

/-! The checked clock selector gives the exact retained block used by
the simultaneous program, for every admissible starting copy count. -/
namespace ThinMatmul.LiveChart
open IntegralAlgebra ChainRows.Prefix.Machine
open PackedBranch PackedBranch.Parallel
open BudgetTransfer (AdaptiveRows)
open LiveCap (Marked Site)
open Adaptive (cfg)
variable {n d m s : ℕ} {F G : Shapes s} {jobs : List Job}
  {V : Dots} {x : Pools} {q : Plan s jobs F G} {z : Adaptive}

theorem active_replay (cross : Front.Crossing) (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (cfg n z) u.chunk q) (I : ℕ) (hi : 0 < I)
    (pos : 0 < n^50) (ok : Pooled jobs (n^50) V x) :
    Space.ActiveBlock n d (Flow.Crop.reader (LiveCap.Inventory.select hm u.hn z)) I pos q ok := by
  obtain ⟨o,B,auth⟩ := original mark
  obtain ⟨lo,hi',size,_,time⟩ := heights mark o
  have picked := Front.begin_chosen hm mark B auth size pos ok
  unfold Space.ActiveBlock
  rw [Flow.Crop.reader_block _ _ _ _ _ _ picked]
  exact (realizes_of_coincides o (Front.begin hm mark B auth size).flow
    (Front.begin_ready hm mark B auth size)
    (fun _ hI => Front.comparison hm mark B auth size cross hI time)).2 I hi

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem rows_replay {L C : ℕ} (cross : Front.Crossing) (hk : 184801 ≤ L) (hc : 220 ≤ C)
    (large : 2*(36*1001+120100)+8 ≤ C/2) :
    AdaptiveRows L C := by
  intro n d hn z a paid hd hu
  obtain ⟨v,good⟩ := LiveCap.live_path hn hd hu z
  let b : BudgetTransfer.Packed L a false := ⟨v,hk,paid,by simp⟩
  refine ⟨b,?_⟩
  intro p m w R small order
  let pick : Flow.Crop.Selector (K R.1) := LiveCap.Inventory.select R.1 hn z
  have x : b.Windows R (Flow.Crop.reader pick) := by
    apply LiveCap.timed_windows (z:=z) (hn:=hn) b good R
    intro s bs U W g _ I _ _ hi jobs F G x V q ok u _ mark
    have hp : 0 < ChainRows.quotient n I bs := by
      unfold ChainRows.quotient
      rw [Body.wiresOf,PackedDigit.cross_length,PackedRestriction.tags_length,PackedRestriction.wire_count]
      unfold SingleRun.issued at hi
      exact Nat.pos_of_mul_pos_left hi
    exact active_replay cross R.1 u mark _ hp _ ok
  have y : b.Companions R small (Flow.Crop.reader pick) 1001 := b.cropped_vectors R small pick le_rfl (LiveCap.Inventory.bounded R.1 hn z)
  obtain ⟨load⟩ := b.window_loaders R small _ order le_rfl large x y
  exact ⟨_,load.readers hc⟩
end ThinMatmul.LiveChart
