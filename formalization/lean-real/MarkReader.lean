import LivePorts
import SeedPolicy

/-! Execute the closing permutation on the retained child. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ThinMatmul.LiveChart.Ticket
open PackedBranch (Job Dots Shapes)
open ThinMatmul.Dyadic (Pair level)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Adaptive (cfg)
open Cut
section
variable {n d s k : ℕ} {V A W : Dots} {jobs : List Job} {F G : Shapes s}
    {u : Site n d s jobs V} {z : Adaptive} {p : Piece u F}
    {ts : List Stamp} (T : Ticket z p) (I m : ℕ)
    (x : Board s n k (stamps n p.1 ++ ts) A) (y : Board s n k ts W)
    (sweep : Sweep z x (stamps n p.1) T.reader T.ranks y)
    (e : Exposed z x (stamps n p.1) T.reader T.ranks y)
    (fresh : ∀ i, (x i).w = baseWidths n s)
    (size : ∀ i, (G i).x = 2^p.2.base)


attribute [local csimp] LiveCap.Computed.route_policy
def getReader := PackedLink.natural ((cfg n z).policy (ticks p) T.state)
theorem eq_reader : @reader = @getReader := rfl
end
end ThinMatmul.LiveChart.Ticket
