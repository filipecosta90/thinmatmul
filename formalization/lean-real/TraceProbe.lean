import TraceTrials
import StraightAlgebraCost

/-! Charge the score tables, bounded path reads and sampler bit
operations for one station at any candidate power. -/
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale SmoothOrders
variable {n L C q d N a b m : ℕ}

namespace Station
variable (p : Station n C L)

def count (q : ℕ) : ℕ :=
  if ok : Φ n ≤ q then
    let row := p.cat.row (p.cat.select q ok)
    let t := copies n q
    let s := row.fits
    let dummy : StoppedList.Input (row.I^t) (row.x^t) (row.y^t) :=
      (⟨0,pow_pos s.copies _⟩,⟨0,pow_pos (s.nonempty.trans_le (le_min_iff.mp s.fits).1) _⟩,
        ⟨0,pow_pos (s.nonempty.trans_le (le_min_iff.mp s.fits).2) _⟩)
    (∑ j, ((row.data j).charge t dummy +
      PacketCost.operations n C t * (PacketCost.bits n C t)^2)) + (∑ j, (row.data j).labelFee t dummy)
  else 0

def cap (N : ℕ) :=
  (SmoothOrders.choices n).card * (N^p.cat.testDegree + 2400*2401*2403^2*N^13) +
    (SmoothOrders.choices n).card * N^p.cat.labelDegree

theorem count_le (h : 2^q ≤ N) : p.count q ≤ p.cap N := by
  unfold count
  split
  · next ok => exact Nat.add_le_add (p.cat.tests_and_packets h ok _) (p.cat.all_labels h ok _)
  exact Nat.zero_le _

end Station

variable {n₁ n₂ : ℕ}

def probes (a : Station n C L) (b : Station n₁ C L) (c : Station n₂ C L) :
    List Entry → ℕ
  | x::y::z::_ => a.count x.1 + b.count y.1 + c.count z.1
  | _ => 0

theorem probes_le (a : Station n C L) (b : Station n₁ C L) (c : Station n₂ C L)
    {xs : List Entry} (hit : xs ∈ trials 3 m) :
    probes a b c xs ≤ a.cap (8*m) + b.cap (8*m) + c.cap (8*m) := by
  obtain ⟨q,_,_,_,_,xs,rfl,h,_,_,_,_,hit,amp⟩ := unroll hit (N:=8*m) le_rfl
  obtain ⟨r,_,_,_,_,xs,rfl,j,_,_,_,_,hit,amp⟩ := unroll hit amp
  obtain ⟨t,_,_,_,_,xs,rfl,k,_,_,_,_,_,_⟩ := unroll hit amp
  exact Nat.add_le_add (Nat.add_le_add (a.count_le h) (b.count_le j)) (c.count_le k)

end ThinMatmul.Cascade.Compile
