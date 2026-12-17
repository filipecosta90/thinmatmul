import Adaptive
import RoutePlay
import LiveSpotsCover
import LiveCross
import LiveEnd
import ChainRouteEnter
import ChainRouteLeave

/-! Coverage of a whole intermediate fibre, including all unmatched
entries, supplies the support premise at the layer. -/
namespace ThinMatmul.LiveChart
open PackedBranch (Job Shapes Dots)
open ThinMatmul.Dyadic (Pair)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Cut (Piece)
noncomputable section
variable {m n d s k : ℕ} {z : Adaptive} {jobs₀ : List Job}
    {F₀ : Shapes s} {A A₀ : Dots} {u : Site n d s jobs₀ A}
    {p : Piece u F₀} {ts : List Stamp}
namespace Ticket
variable (T : Ticket z p)

theorem apply_single (hm : 0 < m) (x : Board s n k (stamps n p.1 ++ ts) A₀) : T.One hm x := by
  intro e es V y j method I f info b a h r exact' ok _ old new left right
    pass hI key physical chart issued sched hit batch roots rank
  have cov := T.covers b ok left right pass hI key physical chart issued
  exact play_step T b a h r exact' old new left right
    pass hI key physical chart issued sched (room b) hit batch roots rank ok.2.1 cov
end Ticket
end
end ThinMatmul.LiveChart

/-! The on-row phase at time zero is the incoming layout. The
terminal phase reports exactly the returned widths and monomials. -/
namespace ThinMatmul.LiveChart.Front
open LiveCap.Inventory (baseWidths)
noncomputable section

theorem crossing : Crossing := by
  intro n d s m b hm V W jobs F G u z c p ps N w ht T
  let J := N.ticket w
  have first : ∀ i, (N.row i).w = baseWidths n s := N.fresh (List.cons_ne_nil _ _)
  have size : ∀ i, (N.src i).x = 2^(p.2.base+p.1.length) :=
    fun i => (N.size i).trans (by rw [ht])
  exact pass_window ht T (J.apply_single hm N.row)
    (fun I => J.open_spots m I N.row first size)
    (fun d ok I => J.close_spots m I d ok T.path.sweep first T.next.size)

end
end ThinMatmul.LiveChart.Front
