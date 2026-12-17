import KernelCostRaw
import RouteHeightTest
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
namespace ThinMatmul.IntegralAlgebra.Modular.Charge
open ReaderSwap PolynomialSplit BinarySplit
open PackedBranch (Job)
open PackedBranch.Parallel hiding Bound
section
variable {m n v w a b c r d B : ℕ} {s : Bool} {hm : 0 < m} {j : Job}

def putBound (S : Split (K hm) (n+1) (p s n) a b c r) (q : Bool)
    (lift : Lifts (ceiling s n) S.lift) (y : Address (n+1) (p s n))
    (i : Cell (n+1) (p s n) (b+r)) :
    Ticket (ceiling s n+3) (value (S.put q y) i) := by
  cases q with
  | true => exact (lift y _ _ _).tick 3
  | false =>
    have h (j k) : Ticket 2 (oneRow (K:=K hm) y i.1 j k) := by
      unfold oneRow
      split
      · exact Ticket.one.tick 1
      exact Ticket.zero.tick 1
    exact ((h _ _).sub (Ticket.shifted (h _) _ _)).weaken (by unfold ceiling; omega)

def getBound (S : Split (K hm) (n+1) (p s n) a b c r) (q : Bool)
    (read : Reads (ceiling s n) S.decode) (y : Address (n+1) (p s n))
    (i : Cell (n+1) (p s n) (b+r+a)) :
    Ticket (ceiling s n+3) (S.get q y (PackedBranch.Parallel.unit i)) := by
  cases q with
  | false => exact (read i _ _ _).tick 3
  | true =>
    suffices h : ∀ t (i : Cell (n+1) t (b+r+a)),
        Ticket (6*t+4) (PackedBranch.Parallel.read r (b+a) c
          (PackedBranch.Parallel.unit (K:=K hm) i y.1) y.2.2) from
      (h _ i).weaken (by unfold ceiling; omega)
    intro t i
    cases t with
    | zero => exact (Ticket.zero.tick 2).weaken (by omega)
    | succ t =>
      rw [PackedBranch.Parallel.read,Q,middle]
      split
      · exact (Ticket.combined (rawUnit i y.1) _ _).tick 4
      exact (Ticket.zero.tick 2).weaken (by omega)

private def castL {u t l : ℕ} (e : c = l)
    (h : Lift (K hm) u t r b c = Lift (K hm) u t r b l)
    {L : Lift (K hm) u t r b l} (hl : Lifts d L) : Lifts d (h.mpr L) := by
  subst c
  exact hl

private def castR {u t l : ℕ} (e : b = l)
    (h : {D : Decoder (K hm) u t r b // DLinear D} = {D : Decoder (K hm) u t r l // DLinear D})
    {L : {D : Decoder (K hm) u t r l // DLinear D}} (hl : Reads d L.val) :
    Reads d (h.mpr L).val := by
  subst b
  exact hl

def firstLift (hn : 0 < n) (hr : 0 < r) (size : c+a = a1 false n*r) :
    Lifts (ceiling false n) (firstMove (K hm) hn hr size).lift := by
  unfold firstMove
  dsimp only
  apply castL size
  exact directional hn hr

def lastDecode (hn : 0 < n) (hr : 0 < r) (size : b+a = n*r) :
    Reads (ceiling true n) (secondMove (K hm) hn hr size).decode := by
  unfold secondMove
  dsimp only
  apply castR size
  exact decodeBound hn hr

end
end ThinMatmul.IntegralAlgebra.Modular.Charge
