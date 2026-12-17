import StraightBill
import StraightRealize
import StraightRootsAll

namespace ThinMatmul.Aspect.Scale
open IntegralAlgebra ChainRows
open MultiTensor (Restriction Rank diag)
open MultiState (Leg Config)
open PackedBranch (config)
open PackedFourier (initial terminal)
open ShortListScale (Φ)
open Population (ell r)
open OuterBlocks (simultaneous)
open Loan (trace roll)
open SmoothOrders (Reserved needed lengthAt commonBits)
open IntegralPlain (Source)

noncomputable section
variable {s : Size} {C A n d m p H : ℕ}

private theorem axis_sizes {q : MultiState.Shape} {B : ℕ}
    (h : GroupSize.Exact q) (pos : 0 < q.x ∧ 0 < q.y ∧ 0 < q.z)
    (cap : q.need ≤ B) :
    q.x ≤ B ∧ q.y ≤ B ∧ q.z ≤ B := by
  cases q with
  | mk x y z side =>
    cases side <;> simp only [GroupSize.Exact,MultiState.Shape.need] at * <;> omega

namespace Itinerary
variable (u : Itinerary s C A n d)

def num := SingleRun.run n (seed C n d) (trace u.ts)
def width (i : Leg) := roll n (capital C d) u.ts (index i)

theorem num_pos : 0 < u.num :=
  (Nat.cast_pos (α:=ℝ)).mp ((Real.rpow_pos_of_pos (by norm_num) _).trans_le u.issued)

theorem width_pos (i : Leg) : 0 < u.width i :=
  (Nat.cast_pos (α:=ℝ)).mp ((Real.rpow_pos_of_pos (by norm_num) _).trans_le (u.low i))

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

theorem pack (hn : 513 ≤ n) (hd : Φ n ≤ d)
    {w : needed n (trace u.ts) → ℕ}
    (R : Reserved n H (lengthAt n (trace u.ts)) p m w) (small : m ≤ 2^commonBits n) :
    let a := resources C n d
    let x := u.width .y
    let y := u.width .z
    let k := u.width .x
    Nonempty (Source (budget a (a*expense d^5) (n^29) (expense d)) u.num x y k m) ∧
      u.num*(x*y) ≤ a ∧ u.num*(y*k) ≤ a ∧ u.num*(x*k) ≤ a := by
  intro a x y k
  have bits := small.trans (Nat.pow_le_pow_right (by decide) ((Initial.common_bits hn).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 29))))
  let arr := arena R.1 a
  let O := config (seed C n d) (capital C d) u.F
  let D := config u.num (roll n (capital C d) u.ts) u.G
  let post : Restriction (D.tensor (K R.1)) (simultaneous (K R.1) u.num x y k) :=
    terminal D le_rfl le_rfl le_rfl le_rfl u.live
  let journey := u.route.play (by omega) u.admissible (padded_group R) (seed C n d) (capital C d)
  have unit := BudgetTransfer.Packed.nonzero R.1
  have pos : GroupSize.Positive O :=
    GroupSize.positive (journey.thenDo post) unit u.num_pos (u.width_pos .y) (u.width_pos .z) (u.width_pos .x)
  have fit : ∀ i, (O.factors i).need ≤ (root R).n := fun i => (u.cap i).trans (root_le R)
  have ax := fun i => axis_sizes (u.regular i) (pos.live i) (fit i)
  let T := initial O (fun _ => root R) fit
  have terms : T.terms = a := by
    rw [show T.terms = _ from PackedFourier.initial_terms O (fun _ => root R) fit]
    change seed C n d * 2^(C*d) * 2^(C*d) * 2^(C*d) * (capacity n)^(2*d) =
      seed C n d * (2^(C*d))^3 * (capacity n)^(2*d)
    ring
  have eq : (O.wires (fun _ => capacity n)).length = a := terms
  let i := arr.positions (diag (K R.1) (O.wires (fun _ => capacity n))) (by
    change 1 * (O.wires (fun _ => capacity n)).length ≤ (Schedule.fin a).size ∧
      1 * (O.wires (fun _ => capacity n)).length ≤ (Schedule.fin a).size ∧
      1 * (O.wires (fun _ => capacity n)).length ≤ (Schedule.fin a).size
    simp [eq])
  have le := GroupSize.sizes T.formula unit u.regular pos
  let j := arr.positions (O.tensor (K R.1)) (by
    change 1 * (GroupSize.xs O).length ≤ (Schedule.fin a).size ∧
      1 * (GroupSize.ys O).length ≤ (Schedule.fin a).size ∧
      1 * (GroupSize.zs O).length ≤ (Schedule.fin a).size
    simp only [one_mul,Schedule.size_fin]
    exact ⟨le.1.trans terms.le,le.2.1.trans terms.le,le.2.2.trans terms.le⟩)
  have start := roots (d:=d) R O fit ax arr rfl rfl i j (cap_le hn hd) bits
  have many : n*r n*ell n ≤ d := by simpa only [Φ,BlockVariance.sigma,Nat.mul_assoc] using hd
  obtain ⟨mid,act⟩ := Route.walk hn many u.brief R bits arr rfl le_rfl (u.jobs_fit hn hd)
    u.admissible u.num_pos (u.width_pos .y) (u.width_pos .z) (u.width_pos .x)
    u.route u.regular (fun l h => h) (seed C n d) (capital C d) post j
  obtain ⟨last,finish⟩ := Arrays.terminal_run (n:=n) (d:=d) (C:=7)
    (P:=BodyColumns.width d) (Q:=BodyColumns.width d) (B:=n^29)
    D le_rfl le_rfl le_rfl le_rfl u.live mid
  have code := (start.seq act).seq finish
  have costs := u.cost hn hd a
  exact ⟨source_of_computes ((T.restrict journey).restrict post) terms code costs.1 costs.2,
    block_fit (I:=u.num) (x:=x) (y:=y) (k:=k) last⟩

end Itinerary
end
end ThinMatmul.Aspect.Scale
