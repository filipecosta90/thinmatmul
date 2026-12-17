import ThinMatmul.WindowResetBlock
import ThinMatmul.WindowPath

/-!
# Generating the table when the physical partition changes

Each call evaluates a prefix of the global computation. The packet
code, work allowance, storage estimate and path count coincide with
those for a fixed partition.
-/
namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget.Block
open Lean.Grind Std BlockVariance BlockVariance.Reader Layer GradedMoments WeightedScan
open WindowPower (Reset Carrier Tuple Tape Table power liftMap checked cacheSlots)
open GradedExpansion (Plan)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N d b k t B : Nat}
    {w : Budget K N d b k} (D : w.Block A) (h : Nat)
local instance (h : Nat) (l : List (Reader K N)) :
    DecidableEq (Carrier h l.length (Space l)) := carrierEq h l

abbrev Index (w : Budget K N d b k) (h t : Nat) :=
  Tuple (Carrier h w.readers.length (Space w.readers)) t

def paths (t : Nat) (z : Index w (h+1) t) :=
  let fs := (D.tape h).steps
  (checked fs (D.tests h) t (gap A N (2*d)) N).expand fs.length z

def inject (w : Budget K N d b k) (h t : Nat) :=
  liftMap (K := K) (S := Carrier h w.readers.length (Space w.readers))
    (Carrier.pad h w.readers.length) t

def target (t : Nat) (x : Index w h t → K) :=
  inject w h t (power (Carrier.copies h w.readers.length (Reset.original D.windows)) t x)

variable (c : w.Packets A t) (X : Fin B → Index w h t → K)

def fill :=
  Table.fill (D.tape h).steps (D.tests h) _ (carrier_nd (h+1) w.readers)
    N c (inject w h t ∘ X)

def cost (B : Nat) :=
  Table.cost (D.tape h).steps _ (carrier_nd (h+1) w.readers) N c B (D.tests h)

def read (data : Table (Carrier (h+1) w.readers.length (Space w.readers)) K B)
    (i : Fin B) (z : Index w (h+1) t) (y : K) :=
  Plan.sumOn (D.paths h t z) fun a =>
    Table.read data (inject w h t (X i)) i a.depth a.slot * (a.coeff*y)

theorem small (hd : d ≤ N^5) (hk : k ≤ N) (z : Index w (h+1) t) :
    (D.paths h t z).length ≤ WindowPath.limit N t d (2*k+16*(parts k w.bands).length) := by
  have hn := Nat.lt_of_lt_of_le (by decide : 0 < 2) w.hn
  have est := (WindowPower.short _ _ (carrier (h+1) w.readers) t _
    hn (Window.Split.gap_pos hn w.twice_pos) (normalize_gap hn _)
    ((D.tape h).valid (2*k) (Nat.mul_pos (by decide) w.hk)) ((D.tape h).last _ _) z).1
  change (D.paths h t z).length ≤ _ at est
  rw [← tests,D.budget] at est
  have depth := Nat.le_trans (Nat.le_of_eq (D.length h)) (w.prefix_depth hd hk)
  exact Nat.le_trans est (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (base_bound w.hn depth) _))

theorem work (E : Exponential A) (localExp : LocalBounds E) (ht : 0 < t)
    (hd : d ≤ N^5) (hk : k ≤ N) (large : 1 < t → N^2 ≤ 2*d) (many : t ≤ B) :
    D.cost h c B ≤ B*(w.ports h).size^t*N^265 := by
  have hn := Nat.lt_of_lt_of_le (by decide : 0 < 2) w.hn
  have pos := Window.Split.gap_pos (A := A) hn w.twice_pos
  have small (m : Nat) (gt : 1 < t) : (m:A)*E.e (-gap A N (2*d))*2 ≤ (m:A) :=
    WindowScore.few E localExp (WindowScore.gap_large hn (large gt)) m t gt
  have est := Table.cost_bound (D.tape h).steps _ (carrier_nd (h+1) w.readers)
    N c B E pos (Stage.cap_large _ hn w.twice_pos) ht (small _) many _
    (D.estimates h E localExp).1
  refine Nat.le_trans (cancel_gap pos est) ?_
  rw [D.length,D.visits,carrier_size]
  have factor : Stage.scoreFactor w.readers = N*(d*slots b w.bands+2*d)+1 := by
    unfold Stage.scoreFactor; rw [w.actions,w.size]
  rw [factor]
  exact w.charge_bound hd hk _ _ _

theorem stored (E : Exponential A) (localExp : LocalBounds E)
    (hd : d ≤ N^5) (hk : k ≤ N) :
    ((D.fill h c X).length:A) ≤ ((N^15:Nat):A)*2*((w.ports h).size:A)^t*
      E.e (-(2*(t:A)*gap A N (2*d))) := by
  rw [fill,Table.size,WindowPower.cacheSlots_length]
  refine Std.le_trans (WindowPower.cache_bound_moment _ _ _ _ _ E (D.estimates h E localExp).1) ?_
  rw [D.visits,carrier_size]
  exact OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.mul_le_mul_of_nonneg_right
      (OrderedRing.mul_le_mul_of_nonneg_right
        (OrderedRing.natCast_le_natCast_of_le _ _ (w.tests_bound hd hk)) (by grind))
      (by rw [← Semiring.natCast_pow]; exact OrderedRing.natCast_nonneg)) (E.nonneg _)

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget.Block
