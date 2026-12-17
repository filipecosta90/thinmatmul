import ThinMatmul.ReaderPolicyDyadicTime
import ThinMatmul.WindowDivision

/-!
# The dyadic window budget with both possible outputs reserved

The lists in `splitBlocks` run from the smallest lengths upwards.
Take their windows in reverse order and start at the largest lengths
in each window. Reversing the list of windows preserves its exact size,
including a partial window, and changes the durations in the same order.
-/
namespace ThinMatmul.ReaderPolicy.DyadicBlock
open Lean.Grind Std BlockVariance BlockVariance.Reader
open Layer GradedMoments WeightedScan
open ReaderResidue (Shape)
attribute [local instance] Semiring.natCast
universe u v

structure Budget (K : Type u) [CommRing K] (N d b k : Nat) where
  bands : List Nat
  hn : 2 ≤ N
  hr : 2^b ≤ N
  hd : 0 < d
  hk : 0 < k
  short : bands.length ≤ k^2
  ps : List (Shape N)
  len : ps.length = 2*d
  setup : Setup (Dual.make K b bands.reverse hn hr ps)
  timed : setup.layout = clock _

namespace Budget
variable {K : Type u} [CommRing K] {N d b k : Nat}
    {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (w : Budget K N d b k)

abbrev readers := Dual.make K b w.bands.reverse w.hn w.hr w.ps
def windows := (parts k w.bands).reverse
def durations := w.windows.map (duration (fun t => 4*Dyadic.visits t b))

theorem duration_eq (b : Nat) (bs : List Nat) :
    duration (fun t => 4*Dyadic.visits t b) bs = ticks b bs := by
  rw [ticks_eq]
  induction bs with
  | nil => simp [duration]
  | cons a bs ih =>
    simp only [duration,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [ih]

theorem duration_total : w.durations.sum = ticks b w.bands.reverse := by
  rw [durations,windows,List.map_reverse,List.sum_reverse,sum_lengths,
    parts_flat w.hk,duration_eq,ticks_reverse]

theorem time (e : Event w.readers) : w.setup.control.time e < w.durations.sum := by
  rw [w.duration_total]
  change w.setup.layout.time e.atRoot e.digit < _
  rw [w.timed]
  exact Dual.make_time K b w.bands.reverse w.hn w.hr w.ps e.atRoot e.digit

def cuts : w.setup.control.Cuts where
  count := (parts k w.bands).length
  window := windowAt w.durations
  mono := window_mono _
  fit e := by
    have h := window_lt w.durations _ (w.time e)
    simpa only [durations,windows,List.length_map,List.length_reverse] using h

theorem count : w.cuts.count = (parts k w.bands).length := rfl

theorem assigned (a b' : List Nat) (t i : Nat) (e : w.durations = a ++ t::b') (hi : i < t) :
    w.cuts.window (a.sum+i) = a.length := by
  change windowAt w.durations _ = _
  rw [e,window_at a b' t i hi]

theorem few_windows : w.cuts.count ≤ k+1 := by
  apply Nat.le_of_mul_le_mul_right _ w.hk
  rw [w.count,Nat.succ_mul,← Nat.pow_two]
  exact Nat.le_trans (parts_count w.hk w.bands) (Nat.add_le_add_right w.short _)

theorem size : w.readers.length = 2*d :=
  (Dual.make_size _ _ _ _ _ _).trans w.len

theorem same : (moves w.readers).Perm (blockMoves (2*d) b w.bands.reverse) :=
  Dual.make_same K d b w.bands.reverse w.hn w.hr w.ps w.len

theorem clock_time (e : Event w.readers) :
    w.setup.control.time e = e.digit.val := by
  change w.setup.layout.time e.atRoot e.digit = _
  rw [w.timed]; rfl

theorem actions_by_duration :
    (moves w.readers).length = 2*d*w.durations.sum := by
  change (moves (w.ps.map _)).length = _
  rw [moves,List.flatMap_map]
  change (w.ps.flatMap (fun _ => (Dual.alphabet b w.bands.reverse w.hr).moves)).length = _
  rw [List.length_flatMap,List.map_const',List.sum_replicate_nat,w.len,
    Dual.chronological,w.duration_total,ticks]

theorem actions : (moves w.readers).length = d*slots b w.bands := by
  rw [w.actions_by_duration,w.duration_total,ticks_reverse,slots,Nat.mul_comm 2 d,Nat.mul_assoc]

theorem padding (root_bound : d ≤ N^5) {h : Nat} (hh : N^12 ≤ h) :
    N^6 * (WindowShear.slots (h+1) (roots w.readers)).size ≤
    (N^6+2) * (WindowShear.slots h (roots w.readers)).size := by
  apply WindowShear.padded_size _ w.hn _ hh
  rw [roots,List.length_map,w.size,show N^6 = N*N^5 from Nat.pow_succ']
  exact Nat.mul_le_mul w.hn root_bound

variable (bias : Bias A) (h : Nat)

theorem depth :
    (w.setup.steps w.cuts bias h w.hn).length =
      (12*d + 2)*(parts k w.bands).length + d*slots b w.bands := by
  rw [w.setup.depth]
  change (6*w.readers.length + 2)*w.cuts.count + (moves w.readers).length = _
  rw [w.size,w.count,w.actions,← Nat.mul_assoc]

theorem budget :
    WindowPower.budget (w.setup.intervals w.cuts bias h w.hn w.hk) =
      2*k + 16*(parts k w.bands).length :=
  w.setup.budget w.cuts bias h w.hn w.hk

theorem boundaries :
    WindowPower.visits (w.setup.intervals w.cuts bias h w.hn w.hk) =
      (24*d + 12)*(parts k w.bands).length + d*slots b w.bands + 1 := by
  rw [w.setup.boundaries]
  change (12*w.readers.length+12)*w.cuts.count + (moves w.readers).length + 1 = _
  rw [w.size,w.count,w.actions,← Nat.mul_assoc]

theorem depth_bound :
    (w.setup.steps w.cuts bias h w.hn).length ≤
      (12*d + 2)*(k+1) + d*(8*2^b*k^2) := by
  rw [w.depth]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ w.few_windows)
    (Nat.mul_le_mul_left _ (Nat.le_trans (slots_short _ _) (Nat.mul_le_mul_left _ w.short)))

variable [DecidableLE A]

theorem storage (t : Nat) (E : Exponential A) (localExp : LocalBounds E) :
    let γ := gap A N (2*d)
    let all := WindowShear.slots (h+1) (roots w.readers)
    let keep := WindowPower.cacheSlots (w.setup.intervals w.cuts bias h w.hn w.hk) all t γ N
    let count := (24*d+12)*(parts k w.bands).length + d*slots b w.bands + 1
    (keep.length:A) ≤ (count:A)*2*(all.size:A)^t*E.e (-(2*(t:A)*γ)) := by
  have few : w.readers.length ≤ 2*(2*d) := by rw [w.size]; omega
  have est := w.setup.storage w.cuts bias h w.hn w.hk
    (Nat.mul_pos (by decide : 0 < 2) w.hd) w.bands.reverse
    (by rw [List.length_reverse]; exact w.short) w.same few t E localExp
  have factor : 12*w.readers.length+12 = 24*d+12 := by rw [w.size]; omega
  dsimp only at est
  erw [factor,w.count,w.actions] at est
  exact est

end Budget
end ThinMatmul.ReaderPolicy.DyadicBlock

namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open Lean.Grind Std BlockVariance BlockVariance.Reader Layer GradedMoments WeightedScan
open WindowPower (Tuple checked cacheSlots cache liftMap power)
open GradedExpansion (Plan)
open SpareCopies (perCopy)
open ReaderResidue (Shape)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {N d b k : Nat}
    {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (w : Budget K N d b k)

theorem short_list (bias : Bias A) (h t : Nat)
    (z : Tuple (WindowShear.Cells (h+1) (roots w.readers)) t) :
    let fs := w.setup.steps w.cuts bias h w.hn
    let bs := w.setup.intervals w.cuts bias h w.hn w.hk
    let γ := gap A N (2*d)
    let terms := (checked fs bs t γ N).expand fs.length z
    terms.length ≤ 2^t * (2*(fs.length*(N^5*N^192))+1)^
      (t+ScanCost.cutoff (6*t*(2*d)*(2*k+16*(parts k w.bands).length)) N) ∧
    (∀ a ∈ terms, a.depth = 0 ∨ (a.depth,a.slot) ∈
      cacheSlots bs (WindowShear.slots (h+1) (roots w.readers)) t γ N) ∧
    ∀ (x : Tuple (WindowShear.Cells h (roots w.readers)) t → K) (y : K),
      let inject := liftMap (Stage.padAll h w.readers) t
      Plan.sumOn terms (fun a =>
        cache fs t (inject (w.setup.mask h t x)) a.depth a.slot * (a.coeff * y)) =
        inject (power (perCopy h (Stage.axis w.readers) w.setup.summed) t x) z * y :=
  w.setup.short_list w.cuts bias h w.hn w.hk (Nat.mul_pos (by decide : 0 < 2) w.hd) t z

/-- A real block of the group partition. The policy, current entry
residues, and choice of orientation and shift can vary between blocks. -/
def ofBlock (K : Type u) [CommRing K] (hn : 2 ≤ N) (hd : 0 < d) (hk : 0 < k)
    (σ : Nat) (bands : List Nat) (mem : bands ∈ splitBlocks N (Dyadic.level N) σ k)
    (ps : List (Shape N)) (len : ps.length = 2*d)
    (leg : Fin 3) (held : Held) (batches : List PackedHistory.Batch)
    (policy : PackedHistory.Policy Nat batches) (other : Frame Nat → Nat → Bool)
    (shift : Frame Nat → Nat → Nat) : Budget K N d (Dyadic.level N) k where
  bands := bands
  hn := hn
  hr := radius hn
  hd := hd
  hk := hk
  short := refine_short (Nat.pow_pos hk) _ _ mem
  ps := ps
  len := len
  setup := {
    leg := leg
    held := held
    batches := batches
    policy := policy
    layout := clock _
    other := other
    shift := shift
    entry := Dual.make_entry _ _ _ _ _ _ }
  timed := rfl

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget
