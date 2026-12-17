import PlaceMask
import HistoryScheduleActual

/-! For the scheduled masks no bound on the supplied digits is needed.
The remaining wire test uses the specified placement and equality. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6200
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
open IntegralAlgebra
open PackedHistory (Batch History empty)
open PackedRestriction (Slot Tag Wire Dimensions Dot tags returning)
open SingleRun (Three radix)
open BudgetTransfer (Packed)
variable {m n d N S L μ u : ℕ} {l : List Batch} {R : Dimensions} {a : Fin 3}
  {plain : Bool} {t : Three n d μ}

def test (n N S : ℕ) (x : History l) (a : Fin 3) (q : Dot) (j : Tag l) :=
  let v := placed (radix n) x a q
  inspect (radix n) a v (coordFee (inputWidth n N) N S) start x j

def price (n N S : ℕ) :=
  let H := inputWidth n N
  2 + N * charge N (coordSize H N) S (fetchFee N H S (coordFee H N S))

theorem selected [DecidableEq (Wire R d)] (hm : 0 < m) (point : Slot → Wire R d)
    (x : History l) {q : Dot} (hq : q ∈ returning u (SingleRun.right n l) a)
    {j : Tag l} (hj : j ∈ tags (radix n) l) (z : Wire R d)
    (hl : l.length ≤ N) (hs : mass l ≤ S) :
    let v := placed (radix n) x a q
    let w := test n N S x a q j
    (decide (point v = z) && w.value) = Recover.detect hm (radix n) a point x q j z ∧
      w.bits ≤ price n N S ∧
      ∀ i, (coord (radix n) x a q i).bits ≤ coordFee (inputWidth n N) N S := by
  let H := inputWidth n N
  let v := placed (radix n) x a q
  let c := coordFee H N S
  have hb := (SingleRun.radix_size n).1
  have sb := radix_fit n N
  have e := coord_ok hb sb x a hl hs (dot_bound hl hq)
  have hh : radix n ≤ 2^coordSize H N :=
    sb.trans (Nat.pow_le_pow_right (by decide) (by unfold coordSize H;omega))
  obtain ⟨eq,cost⟩ := inspect_le hb sb a v c (begin _) (origin N H S) x j (by omega) hs
  have step := measure_cost (N:=N) hb hh e.1 a (fetchFee N H S c) x j hj (begin _) (by omega) hs
  refine ⟨?_,cost.trans (step.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)),e.2⟩
  rw [← accepts_eq]
  change (decide (point v = z) && (inspect (radix n) a v c start x j).value) = _
  rw [eq,measure_eq]
  unfold v
  rw [placed_eq]
  rfl

theorem actual [DecidableEq (Wire R d)] (b : Packed L t plain) (h : l ∈ t.lists)
    (hm : 0 < m) (point : Slot → Wire R d) (x : History l) {q : Dot}
    (hq : q ∈ returning u (SingleRun.right n l) a)
    {j : Tag l} (hj : j ∈ tags (radix n) l) (z : Wire R d) :
    let v := placed (radix n) x a q
    let w := test n (n^6) (n^100) x a q j
    (decide (point v = z) && w.value) = Recover.detect hm (radix n) a point x q j z ∧
      w.bits ≤ price n (n^6) (n^100) ∧
      ∀ i, (coord (radix n) x a q i).bits ≤ coordFee (inputWidth n (n^6)) (n^6) (n^100) :=
  selected hm point x hq hj z (length_bound b h)
    ((Nat.le_add_left ..).trans (b.batch_sum h))

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
