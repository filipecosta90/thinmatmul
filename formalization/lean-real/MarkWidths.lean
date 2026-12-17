import MarkRoute

set_option autoImplicit false
namespace ThinMatmul.RunClock.Config
open ReaderPolicy ReaderPolicy.DyadicBlock ReaderPolicy.Shared
open PackedHistory (History)
open LiveCap.Inventory (profile)
variable {s b : ℕ} {c : Counts} (a : Config)
attribute [local csimp] LiveCap.Computed.route_policy
def finishWidths (b₀ r : ℕ) (hr : 2^b ≤ a.n) (w : State s c)
    (v : History (a.batches (itinerary b b₀ r) c)) (z : Bool) :=
  profile a.n s (PackedLink.natural (a.policy (itinerary b b₀ r) w))
    (params (Dual.alphabet b (bandList b₀ r) hr)) v (ticks b (bandList b₀ r)) z
theorem eq_finishWidths : @finalWidths = @finishWidths := rfl
end ThinMatmul.RunClock.Config
