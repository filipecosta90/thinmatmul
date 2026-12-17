import PlacePrefix

/-! Construct all four arguments of the integer residue test. The
suffix length comes from a scan of the actual remaining ranks. The
prefix contains just the digits already passed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
open PackedHistory (Batch Rank History)
open PackedRestriction (Slot)
open Word
variable {b : Batch} {B H S N k i : ℕ} {p : PackedHistory.Columns} {u : Buffer}
  {l : List Batch}

def prepare (B : ℕ) (a : Fin 3) (v : Slot) (c : ℕ) (u : Buffer)
    (r : Rank b) (x : History l) (i : ℕ) : Invoice Inputs :=
  let t := read B b.held i x
  let d := power (put B) t.value.length
  let past := u b.held i
  let g := packDigits B past.value
  let h := rankDigit B r i
  ⟨⟨put d.val,put (row a b v i),put g.val,put h.val⟩,
   t.bits + d.size^3 + c + past.bits + g.size^3 + h.size^3 + 12⟩

theorem prepare_eq (B : ℕ) (a : Fin 3) (v : Slot) (c : ℕ)
    (cache : Cached N H S k u p) (r : Rank b) (x : History l) (i : ℕ) :
    (prepare B a v c u r x i).value = fields B l a p r v i := by
  simp only [prepare,fields,read_eq,power_val,put,PackedHistory.stream_length,PackedHistory.ts,
    (cache _ _).1,packDigits_eq,rankDigit_val]

def prepareFee (N H S c : ℕ) := N*sliceFee H S+1 + ((H+1+1)*N+1)^3 + c +
  (1+N*readFee N H S) + (packSize H N)^3 + (fieldSize H S)^3 + 12

theorem prepare_le (hb : 4 ≤ B) (sb : B ≤ 2^H) (a : Fin 3) (v : Slot) (c : ℕ)
    (hp : prior B k p) (hk : k ≤ N) (cache : Cached N H S k u p)
    (r : Rank b) (x : History l) (hi : i < PackedHistory.width B b)
    (hl : l.length ≤ N) (sm : b.s+mass l ≤ S) :
    (prepare B a v c u r x i).bits ≤ prepareFee N H S c := by
  have e := (read_le hb sb x b.held i (show mass l ≤ S by omega)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)
  have t : (read B b.held i x).value.length ≤ N := by
    rw [read_eq,PackedHistory.stream_length]
    exact List.countP_le_length.trans hl
  have f : (put B).size ≤ H+1 := put_size (by rw [Int.natAbs_natCast];omega)
  have h : (power (put B) (read B b.held i x).value.length).size ≤ (H+1+1)*N+1 := by
    rw [power_size]
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right f 1) t) 1
  obtain ⟨eq,cost⟩ := cache b.held i
  obtain ⟨size,allow⟩ := hp b.held i
  have len := size.trans hk
  have g : (packDigits B (u b.held i).value).size ≤ packSize H N := by
    rw [eq]
    exact (packDigits_le sb len allow).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)
  have z := rankDigit_size sb r (show b.s ≤ S by omega) hi hb
  have pre := cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) 1)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add e (Nat.pow_le_pow_left h 3)) c)
    pre) (Nat.pow_le_pow_left g 3)) (Nat.pow_le_pow_left z 3)) 12

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
