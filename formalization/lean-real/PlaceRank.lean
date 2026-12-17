import HistoryMaskEvaluation

/-! A rank digit is requested only inside the public width of the
batch. Compute the binomial coefficient by the product recurrence,
and account for the powers even on failed width tests. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
open PackedHistory (Batch Rank History first width digit)
open LiveCap.Computed.Unrank
open Word
variable {b : Batch} {B H S i : ℕ}

def fieldSize (H S : ℕ) := (H+1+1)*S + 2*S + 2*H + 16

def rankDigit (B : ℕ) (r : Rank b) (i : ℕ) :=
  let d := put ((B-2 : ℕ) : ℤ)
  plus (rem (quot (put r.val) (power d i)) d) (put 1)

theorem rankDigit_val (B : ℕ) (r : Rank b) (i : ℕ) :
    (rankDigit B r i).val = digit B r i := by
  simp only [rankDigit,plus,rem,quot,power_val,put,digit,Int.natCast_emod,
    Int.natCast_ediv,Int.natCast_pow]

theorem rankDigit_size (sb : B ≤ 2^H) (r : Rank b) (l : b.s ≤ S) (h : i < width B b)
    (hb : 4 ≤ B) : (rankDigit B r i).size ≤ fieldSize H S := by
  have u : (put (r.val : ℤ)).size ≤ S+1 :=
    put_size (by rw [Int.natAbs_natCast];exact (r.isLt.le.trans (PackedHistory.bin_le ..)).trans (Nat.pow_le_pow_right (by decide) l))
  have v : (put ((B-2 : ℕ) : ℤ)).size ≤ H+1 :=
    put_size (by rw [Int.natAbs_natCast];omega)
  have e := Nat.mul_le_mul (Nat.add_le_add_right v 1)
    (h.le.trans ((PackedHistory.width_spec hb b).1.trans l))
  simp only [rankDigit,plus,rem,quot,power_size,show (put 1).size=1 from rfl,fieldSize]
  omega

def seek (B m : ℕ) : ℕ → Invoice ℕ
  | 0 => ⟨0,1⟩
  | n+1 =>
    let p := power (put ((B-2 : ℕ) : ℤ)) n
    let fee := (p.size+(put m).size+5)^3
    if (m:ℤ) ≤ p.val then
      let r := seek B m n
      ⟨r.value,fee+r.bits⟩
    else ⟨n+1,fee⟩

theorem seek_eq (B m n : ℕ) : (seek B m n).value = PackedHistory.first (B-2) m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [seek,power_val,put,PackedHistory.first,← Int.natCast_pow,Int.ofNat_le]
    split <;> simp only [ih]

theorem seek_le {m n : ℕ} (sb : B ≤ 2^H) (sm : m ≤ 2^S) (sn : n ≤ S) :
    (seek B m n).bits ≤ n*(fieldSize H S)^3 + 1 := by
  induction n with
  | zero => simp [seek]
  | succ n ih =>
    have v : (put ((B-2 : ℕ) : ℤ)).size ≤ H+1 :=
      put_size (by rw [Int.natAbs_natCast];omega)
    have u : (put m).size ≤ S+1 := put_size (by rw [Int.natAbs_natCast];omega)
    have e := Nat.mul_le_mul (Nat.add_le_add_right v 1) (show n ≤ S by omega)
    have p := Nat.pow_le_pow_left
      (show (power (put ((B-2 : ℕ) : ℤ)) n).size+(put m).size+5 ≤ fieldSize H S by
        rw [power_size,fieldSize];omega) 3
    specialize ih (by omega)
    rw [Nat.succ_mul,seek]
    split <;> dsimp only <;> omega

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
