import ThinMatmul.WindowMask
import ThinMatmul.WindowBudget
import ThinMatmul.ReaderPolicyDyadic

/-!
# Short lists for the sum over histories

All selectors, local frames, tensor factorizations, grades and
correction steps are generated from a single setup. The input to
the cache is the padded, validated array. The output is the padded
tensor power of the sum of the prescribed branch maps.
-/
namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind Std BlockVariance BlockVariance.Reader WindowShear SpareCopies
open Layer GradedMoments WeightedScan GradedExpansion
open WindowPower (Tuple cacheSlots cache power checked liftMap visits)
open ScanCost (cutoff)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
    {N d b k : Nat} {l : List (Reader K N)}
    (s : Setup l) (r : s.control.Cuts) (bias : Bias A) (h : Nat) (hn : 2 ≤ N)

def steps := Stage.steps bias h hn r.stages
def intervals (hk : 0 < k) := Stage.intervals bias h hn r.stages hk

theorem depth :
    (s.steps r bias h hn).length = (6*l.length + 2)*r.count + (moves l).length := by
  rw [steps,Stage.steps,Stage.length,r.count_eq,r.total]

theorem budget (hk : 0 < k) :
    WindowPower.budget (s.intervals r bias h hn hk) = 2*k + 16*r.count := by
  rw [intervals,per_block,r.count_eq]

theorem boundaries (hk : 0 < k) : visits (s.intervals r bias h hn hk) =
    (12*l.length+12)*r.count + (moves l).length + 1 := by
  rw [intervals,Stage.times,r.count_eq,← steps,s.depth]
  grind

theorem evaluate (t : Nat) (x : Vec K (Tuple (Cells h (roots l)) t)) :
    let inject := liftMap (Stage.padAll h l) t
    power (Layer.run (s.steps r bias h hn)) t (inject (s.mask h t x)) =
      inject (power (perCopy h (Stage.axis l) s.summed) t x) := by
  exact (congrFun (Stage.tensor_run bias h hn r.stages t) (s.mask h t x)).trans
    (congrArg (liftMap (Stage.padAll h l) t) (congrFun (s.mask_product h r t) x))

variable [DecidableLE A]

theorem short_list (hk : 0 < k) (hd : 0 < d) (t : Nat)
    (z : Tuple (Cells (h+1) (roots l)) t) :
    let fs := s.steps r bias h hn
    let bs := s.intervals r bias h hn hk
    let γ := gap A N d
    let terms := (checked fs bs t γ N).expand fs.length z
    terms.length ≤ 2^t * (2*(fs.length*(N^5*N^192))+1)^
      (t+cutoff (6*t*d*(2*k+16*r.count)) N) ∧
    (∀ a ∈ terms, a.depth = 0 ∨
      (a.depth,a.slot) ∈ cacheSlots bs (slots (h+1) (roots l)) t γ N) ∧
    ∀ (x : Tuple (Cells h (roots l)) t → K) (y : K),
      let inject := liftMap (Stage.padAll h l) t
      Plan.sumOn terms (fun a =>
        cache fs t (inject (s.mask h t x)) a.depth a.slot * (a.coeff * y)) =
        inject (power (perCopy h (Stage.axis l) s.summed) t x) z * y := by
  obtain ⟨count,stored,eq⟩ := Stage.expansion bias h hn r.stages hk hd t z
  rw [r.count_eq] at count
  refine ⟨count,stored,fun x y => ?_⟩
  exact (eq _ y).trans (congrArg (fun v => v z * y) (s.evaluate r bias h hn t x))

theorem storage (hk : 0 < k) (hd : 0 < d) (bands : List Nat) (short : bands.length ≤ k^2)
    (same : (moves l).Perm (blockMoves d b bands)) (few : l.length ≤ 2*d)
    (t : Nat) (E : Exponential A) (localExp : LocalBounds E) :
    let γ := gap A N d
    let all := slots (h+1) (roots l)
    let keep := cacheSlots (s.intervals r bias h hn hk) all t γ N
    let count := (12*l.length+12)*r.count + (moves l).length + 1
    (keep.length:A) ≤ (count:A)*2*(all.size:A)^t*E.e (-(2*(t:A)*γ)) := by
  have est := Stage.storage bias h hn r.stages hk hd bands short same s.flat few t E localExp
  dsimp only at est
  rw [← Stage.times bias h hn r.stages hk,← intervals,s.boundaries] at est
  exact est

end ThinMatmul.ReaderPolicy.Setup
