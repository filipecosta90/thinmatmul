import PlaceWireRead
import PlaceWireActual

/-! Compute the active column count with the product recurrence and
bounded width search. This removes the recursively defined binomial
coefficient even from loop bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open LiveCap.Computed.Unrank
open PackedHistory (Batch)
open SingleRun (radix)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (fieldSize sliceFee inputWidth)
variable {N S H B n : ℕ}

def span (B : ℕ) : List Batch → Invoice ℕ
  | [] => ⟨0,1⟩
  | b::l =>
    let c := rise b.s b.k
    let w := Mask.seek B c.value b.s
    let y := span B l
    ⟨max w.value y.value,
      c.ops*(2*b.s+1)^2 + w.bits + 12 + (w.value.log2+y.value.log2+8)^2 + y.bits⟩

theorem span_eq (B : ℕ) (l : List Batch) :
    (span B l).value = SingleRun.columns B l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [span,SingleRun.columns,Mask.seek_eq,rise_eq,ih,PackedHistory.width,PackedHistory.Batch.M]

def clockFee (H N S : ℕ) := N*(sliceFee H S+(S+S+8)^2) + 1

theorem span_cost (n : ℕ) (l : List Batch) (hl : l.length ≤ N) (hs : mass l ≤ S) :
    (span (radix n) l).bits ≤ clockFee (inputWidth n N) N S := by
  let H := inputWidth n N
  have sb := Mask.radix_fit n N
  suffices v : (span (radix n) l).bits ≤ clockFee H l.length S by
    exact v.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)
  clear hl
  induction l with
  | nil => simp [span,clockFee]
  | cons b l ih =>
    change b.s + mass l ≤ S at hs
    have le : b.s ≤ S := by omega
    have tail := ih (by omega)
    have w := Mask.seek_le sb ((PackedHistory.bin_le b.s b.k).trans
      (Nat.pow_le_pow_right (by decide) le)) le
    have u : (rise b.s b.k).ops*(2*b.s+1)^2 ≤ (6*S+2)*(2*S+1)^2 := by
      rw [(rise_cost b.s b.k b.fit).1]
      have := b.fit
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    have x : (Mask.seek (radix n) (PackedHistory.bin b.s b.k) b.s).value.log2 ≤ S := by
      rw [Mask.seek_eq]
      exact (Nat.log2_le_self _).trans
        ((PackedHistory.width_spec (SingleRun.radix_size n).1 b).1.trans le)
    have y : (span (radix n) l).value.log2 ≤ S := by
      rw [span_eq]
      exact (Nat.log2_le_self _).trans ((columns_le ..).trans (by omega))
    have z := Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add x y) 8) 2
    have up := Nat.mul_le_mul_right ((fieldSize H S)^3) le
    unfold H at *
    unfold clockFee at tail ⊢
    rw [List.length_cons,Nat.succ_mul l.length,span]
    simp only [rise_eq,sliceFee] at tail ⊢
    omega

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
