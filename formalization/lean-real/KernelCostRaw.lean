import KernelCostColumns

/-! Uniform accounting for the direct and directional maps. The
two direction solves and the projected inverse are priced separately
so that an invocation on an input impulse also covers every inner call. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ThinMatmul.IntegralAlgebra.Modular.Charge
open ReaderSwap PolynomialSplit BinarySplit
open PackedBranch.Parallel hiding Bound
variable {m u t n v w a b c r d : ℕ} {s : Bool} {hm : 0 < m}

def ceiling (s : Bool) (n : ℕ) :=
  128 + 16*p s n + 2*solvePrice n 2 + restorePrice s n 16

def Lifts (d : ℕ) (L : Lift (K hm) u t r b c) :=
  ∀ (x : Address u t) i j k, Ticket d (L.put (onePoly x) i j k)

def Reads (d : ℕ) (D : Decoder (K hm) u t r b) :=
  ∀ {l : ℕ} (x : Cell u t l) i j k, Ticket d (D.get (PackedBranch.Parallel.unit x) i j k)

def rawUnit {l : ℕ} (x : Cell u t l) (i j k) :
    Ticket 2 (PackedBranch.Parallel.unit (K:=K hm) x i j k) := by
  unfold PackedBranch.Parallel.unit
  split
  · exact Ticket.one.tick 1
  exact Ticket.zero.tick 1

def rawPoly (x : Address u t) (i k) :
    Ticket 2 (onePoly (K:=K hm) x i k) := by
  unfold onePoly
  split
  · exact Ticket.one.tick 1
  exact Ticket.zero.tick 1

def plainIn (ht : 0 < t) (size : t*r=b+c) (hd : 16*t+32 ≤ d) :
    Lifts d (plainAt (K hm) u ht size) := by
  cases t with
  | zero => omega
  | succ t =>
    intro x i j k
    refine Ticket.weaken (Ticket.merged _ ?_ _ _ _ _) (by omega)
    intro a
    unfold PolynomialSplit.pack
    split
    · exact Ticket.zero.tick 3
    split
    · exact (rawPoly ..).tick 2
    exact Ticket.zero.tick 3

def plainRead (ht : 0 < t) (size : b ≤ t*r) (hd : 16*t+32 ≤ d) :
    Reads d (plainOut (K hm) u ht size).val := by
  cases t with
  | zero => omega
  | succ t =>
    intro l x i j k
    refine Ticket.weaken (Ticket.back (rawUnit x i)
      (fun k => (Ticket.combined (rawUnit x i) r ((t+1)*r+k)).neg) r j k) (by omega)

def directional (hn : 0 < n) (hr : 0 < r) :
    Lifts (ceiling s n) (directionLift (K hm) s hn hr) := by
  intro x i j k
  change Ticket _ (ReaderSwap.row (directions (coeff
    (request s (onePoly (K:=K hm) x) (ReaderResidue.label hr k)))) i j (k/r))
  unfold ReaderSwap.row
  split
  · refine Ticket.weaken ((dirs (coeffH (a:=2) ?_) _ _).tick 5) (by unfold ceiling; omega)
    exact fun _ => rawPoly _ _ _
  exact (Ticket.zero.tick 4).weaken (by unfold ceiling; omega)

def decodeBound (hn : 0 < n) (hr : 0 < r) :
    Reads (ceiling s n) (directionDecoder (K hm) s hn hr) := by
  intro l x i j k
  change Ticket _ (ReaderSwap.decode
    (project hn (gather s (ReaderResidue.label hr k) (PackedBranch.Parallel.unit (K:=K hm) x))) i j (k/r))
  refine Ticket.weaken ((undoH (a:=16) ?_ _ _ _).tick 5) (by unfold ceiling; omega)
  intro z v
  exact (rawUnit x _ _ _).sub (dirs (a:=2) (fun _ => rawUnit x _ _ _) _ _)

end ThinMatmul.IntegralAlgebra.Modular.Charge
