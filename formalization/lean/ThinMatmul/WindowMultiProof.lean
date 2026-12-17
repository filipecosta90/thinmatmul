import ThinMatmul.WindowMulti

/-!
# Short lists and storage for a block on several roots

The slot multiplicity and the schedule of possible digits are checked
on the block as a whole. The grade budget is independent of the
number of splits within a window. Endpoint tests still count every
step and both sides of a shared boundary.
-/
namespace ThinMatmul.BlockVariance.Reader.Stage
open Lean.Grind Std ThinMatmul.Layer ThinMatmul.GradedMoments
open ThinMatmul.WindowShear ThinMatmul.WeightedScan ThinMatmul.GradedExpansion
open ThinMatmul.WindowPower (Tape cacheSlots visits checked Tuple cache power)
open ThinMatmul.ScanCost (cutoff)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
    {N d b k B : Nat} {l : List (Reader K N)}
    (bias : Bias A) (h : Nat) (hn : 2 ≤ N) (ws : List (Stage l))

def steps := (program bias h hn ws).flatMap Chunk.steps

def intervals (hk : 0 < k) := Tape.intervals (program bias h hn ws) (2*k) (by omega)

theorem times (hk : 0 < k) :
    visits (intervals bias h hn ws hk) =
      (steps bias h hn ws).length + 1 + (6*l.length+10)*ws.length := by
  rw [intervals,Tape.interval_visits]
  have eq : ∀ c ∈ program bias h hn ws,
      (Program.steps c.inside).length + c.inside.length = 6*l.length+10 := by
    intro c hc
    have count := eight bias h hn ws c hc
    rw [count]
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hc
    erw [compile,chunk,widenProgram_depth,vary_depth]
    rw [show (roots l).length = l.length from List.length_map _]
  rw [List.map_congr_left (fun c hc => eq c hc),List.map_const',List.sum_replicate_nat,
    show (program bias h hn ws).length = ws.length from List.length_map _,Nat.mul_comm ws.length]
  rfl

variable [DecidableLE A]

theorem storage (hk : 0 < k) (hd : 0 < d) (bands : List Nat) (short : bands.length ≤ k^2)
    (same : (moves l).Perm (blockMoves d b bands))
    (flat : ∀ x, multiplicity (roots l) x = B) (few : l.length ≤ 2*d)
    (t : Nat) (E : Exponential A) (localExp : LocalBounds E) :
    let γ := gap A N d
    let all := slots (h+1) (roots l)
    let keep := cacheSlots (intervals bias h hn ws hk) all t γ N
    let count := (steps bias h hn ws).length + 1 + (6*l.length+10)*ws.length
    (keep.length:A) ≤ (count:A)*2*(all.size:A)^t*E.e (-(2*(t:A)*γ)) := by
  have pos := Window.Split.gap_pos (A:=A) (show 0 < N by omega) hd
  have bound := WindowPower.cacheSlots_bound _ _ t _ N E localExp (Std.le_of_lt pos)
    (laws bias h hn ws hk bands short same flat few)
  erw [times bias h hn ws hk] at bound
  exact bound

theorem expansion (hk : 0 < k) (hd : 0 < d) (t : Nat)
    (s : WindowPower.Tuple (Cells (h+1) (roots l)) t) :
    let fs := steps bias h hn ws
    let bs := intervals bias h hn ws hk
    let γ := gap A N d
    let terms := (checked fs bs t γ N).expand fs.length s
    terms.length ≤ 2^t * (2*(fs.length*(N^5*N^192))+1)^
      (t+cutoff (6*t*d*(2*k+16*ws.length)) N) ∧
    (∀ z ∈ terms, z.depth = 0 ∨
      (z.depth,z.slot) ∈ cacheSlots bs (slots (h+1) (roots l)) t γ N) ∧
    ∀ (x : WindowPower.Tuple (Cells (h+1) (roots l)) t → K) (y : K),
      Plan.sumOn terms (fun z => cache fs t x z.depth z.slot * (z.coeff * y)) =
        power (Layer.run fs) t x s * y := by
  have hN : 0 < N := by omega
  have e := WindowPower.block_expansion _ (eight bias h hn ws) (slots (h+1) (roots l))
    t (2*k) (by omega) _ hN (Window.Split.gap_pos (A:=A) hN hd) (normalize_gap hN d) s
  rw [show (program bias h hn ws).length = ws.length from List.length_map _] at e
  exact e

end ThinMatmul.BlockVariance.Reader.Stage
