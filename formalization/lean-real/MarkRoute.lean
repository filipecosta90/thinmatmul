import ChainRouteObserve
import SeedPolicy

/-! The return path uses the same explicit clock as the forward policy. -/
set_option autoImplicit false
namespace ThinMatmul.RunClock.Config
open BlockVariance BlockVariance.Reader ReaderPolicy ReaderPolicy.Shared
open ReaderPolicy.DyadicBlock ReaderResidue
open PackedHistory (History)
universe u
variable {s b : Nat} {c : Counts} (a : Config)
    (K : Type u) [Lean.Grind.CommRing K] (b₀ r : Nat) (hn : 4 ≤ a.n) (hr : 2^b ≤ a.n)
    (ps : List (Shape a.n)) (w : State s c) (held : Held) (short : r ≤ Population.ell a.n)
    (v : History (a.batches (itinerary b b₀ r) c))
    (M : Fin s → Fin (2^b₀))

attribute [local csimp] LiveCap.Computed.route_policy

def runRouted : Setup (a.readers K b₀ r hn hr ps) where
  leg := 0
  batches := a.batches (itinerary b b₀ r) c
  policy := PackedLink.natural (a.policy (itinerary b b₀ r) w)
  held := held
  layout := clock _
  shift := RunClock.shift (itinerary b b₀ r)
  other := Shared.change 0 (PackedLink.natural (a.policy (itinerary b b₀ r) w))
  entry := Dual.make_entry _ _ _ _ _ _

theorem eq_routed : @routed = @runRouted := rfl
attribute [local csimp] eq_routed

def runOrigin (j : Fin s) :=
  let P := PackedLink.natural (a.policy (itinerary b b₀ r) w)
  let e := twists (stride b b₀) (choice 0 P v j.val) (ticks b (bandList b₀ r))
  e.undo (label (stride_pos _ _) (M j).val)

theorem eq_origin : @origin = @runOrigin := rfl
attribute [local csimp] eq_origin

def runStarts := entries b₀ r hn hr short (List.ofFn (a.origin b₀ r w v M))
theorem eq_starts : @starts = @runStarts := rfl
attribute [local csimp] eq_starts

def runLanding := a.routed K b₀ r hn hr (a.starts b₀ r hn hr w short v M) w held
theorem eq_landing : @landing = @runLanding := rfl
def runPorts := a.readers K b₀ r hn hr (a.starts b₀ r hn hr w short v M)
theorem eq_ports : @ports = @runPorts := rfl

def runOrder (j : Fin s) :=
  front 0 j.val (PackedLink.natural (a.policy (itinerary b b₀ r) w)) v (ticks b (bandList b₀ r))
theorem eq_order : @order = @runOrder := rfl

attribute [local csimp] eq_ports
def runNumber {x : Reader K a.n} (i : Cursor x (a.ports K b₀ r hn hr w short v M)) :
    Fin s := ⟨i.index,(a.number K b₀ r hn hr w short v M i).isLt⟩
theorem eq_number : @number = @runNumber := rfl
end ThinMatmul.RunClock.Config
