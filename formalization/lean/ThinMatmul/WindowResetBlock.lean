import ThinMatmul.WindowResetRun
import ThinMatmul.WindowOuter
import ThinMatmul.WindowGenerated

/-!
# One grade budget for a block of changing layouts

All windows use the same physical address space. Their partitions
and local stages may change. The input to the block specifies the
windows and their total number of possible moves. Neither the
inner grade bounds nor the scan cap are assumptions.
-/
namespace ThinMatmul.WindowPower.Reset
open Lean.Grind Std BlockVariance BlockVariance.Reader Layer GradedMoments WeightedScan
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N r d m : Nat} {S : Type}
    {g : S → A} (bias : Bias A) (h : Nat) (hn : 2 ≤ N) (ws : List (Reset K N r g))

theorem inner (all : Schedule (Carrier (h+1) r S)) (nd : all.entries.Nodup)
    (hd : 0 < d) (few : r ≤ 2*d) (many : r ≤ m) (E : Exponential A) (localExp : LocalBounds E) :
    Moments (sequence bias h hn ws).inner all (gap A N d) N E ∧
    Bounded (sequence bias h hn ws).inner N (gap A N d) (((N*m+1:Nat):A)*gap A N d) := by
  induction ws with
  | nil =>
    constructor <;> intro a ha <;> contradiction
  | cons w ws ih =>
    have test := w.moments bias h hn all nd hd few E localExp
    have cap := w.bounded bias h hn hd many
    constructor
    · intro a ha
      rcases List.mem_append.mp ha with old|rest
      · exact test a old
      · obtain ⟨a,hx,rfl⟩ := List.mem_map.mp rest
        exact ih.1 a hx
    · intro a ha
      rcases List.mem_append.mp ha with old|rest
      · exact cap a old
      · obtain ⟨a,hx,rfl⟩ := List.mem_map.mp rest
        exact ih.2 a hx

end ThinMatmul.WindowPower.Reset

namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open Lean.Grind Std BlockVariance BlockVariance.Reader Layer GradedMoments WeightedScan
open WindowPower (Reset Carrier Tuple Tape)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N d b k : Nat} {w : Budget K N d b k}

structure Block (w : Budget K N d b k) (A : Type v) [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] where
  windows : List (Reset K N w.readers.length (globalGrade A w.readers))
  count : windows.length = (parts k w.bands).length
  total : (windows.map Reset.moves).sum = (moves w.readers).length

namespace Block
variable (D : w.Block A) (h : Nat)

def tape := Reset.sequence fieldBias h w.hn D.windows
def tests := (D.tape h).bands (2*k) (Nat.mul_pos (by decide) w.hk)

theorem length : (D.tape h).steps.length =
    (12*d+2)*(parts k w.bands).length+d*slots b w.bands := by
  rw [tape,Reset.depth,D.total,D.count,w.actions,w.size]
  grind

theorem budget : WindowPower.budget (D.tests h) = 2*k+16*(parts k w.bands).length := by
  rw [tests,Tape.sum,tape,Reset.budget_eq,D.count]

theorem visits : WindowPower.visits (D.tests h) =
    (24*d+12)*(parts k w.bands).length + d*slots b w.bands + 1 := by
  change (D.tape h).steps.length+1-0 + WindowPower.visits (D.tape h).inner = _
  rw [D.length,tape,Reset.times,D.count,w.size]
  grind

theorem estimates (E : Exponential A) (localExp : LocalBounds E) :
    WindowPower.Moments (D.tests h) (carrier (h+1) w.readers) (gap A N (2*d)) N E ∧
    WindowPower.Bounded (D.tests h) N (gap A N (2*d))
      ((Stage.scoreFactor w.readers:A)*gap A N (2*d)) := by
  have few : w.readers.length ≤ 2*(2*d) := by rw [w.size]; omega
  obtain ⟨test,cap⟩ := Reset.inner fieldBias h w.hn D.windows _ (carrier_nd (h+1) w.readers)
    w.twice_pos few (Nat.le_add_left w.readers.length (moves w.readers).length) E localExp
  exact outer_bands A (h+1) w.readers w.hn w.hk w.bands.reverse
    (by rw [List.length_reverse]; exact w.short) w.same w.setup.flat w.twice_pos E localExp
    (D.tape h) test cap

end Block
end ThinMatmul.ReaderPolicy.DyadicBlock.Budget
