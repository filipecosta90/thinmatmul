import RamFlatMasks

/-! The root test, mask generation and address pass on the selected
panel code. Address visits here exclude computing the code's internal
gates and output functions. -/
namespace ThinMatmul.WordRAM.Flat
open Straight
set_option exponentiation.threshold 262144
namespace Choice

def scan (r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 => if (j+1)^262144 ≤ r then (j+1,1)
    else let a := scan r j; (a.1,a.2+1)

theorem scan_spec (r n : ℕ) :
    (scan r n).1 = Nat.findGreatest (fun j => j^262144 ≤ r) n ∧ (scan r n).2 ≤ n := by
  induction n with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    rw [scan,Nat.findGreatest_succ]
    split
    · exact ⟨rfl,Nat.succ_pos _⟩
    · exact ⟨ih.1,Nat.succ_le_succ ih.2⟩

def test (a b : ℕ) := scan (min a b) (min a b)

theorem test_spec (a b : ℕ) :
    (test a b).1 = span a b ∧ (test a b).2 ≤ min a b := scan_spec _ _

def bits (r : ℕ) := 262144*(r+1)

theorem partial_bound {j k r : ℕ} (jk : j ≤ r) (hk : k ≤ 262144) :
    j^k < 2^bits r := by
  apply lt_of_le_of_lt (Nat.pow_le_pow_left
    (jk.trans (le_of_lt (Nat.lt_two_pow_self (n:=r)))) k)
  rw [←pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by
    have h := Nat.mul_le_mul_left r hk
    unfold bits
    omega)

/-- Repeated multiplication by the candidate, allowing 128 bit
operations per pair of bit positions in a schoolbook product. -/
def trials (a b : ℕ) :=
  (test a b).2 * (128*262144*bits (min a b)^2)

def search (r : ℕ) := r * (128*262144*bits r^2)

theorem trials_bound {a b r : ℕ} (ha : a ≤ r) : trials a b ≤ search r := by
  have h := (min_le_left a b).trans ha
  exact Nat.mul_le_mul ((test_spec a b).2.trans h)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)) _))

variable {a b r : ℕ} (ha : 0 < a) (hb : 0 < b)

def panel : Named a b (span a b) :=
  let s := span_spec ha hb
  ⟨panelCode s.2.1 s.2.2.1 s.1,inferInstance⟩

theorem panel_bound :
    (panel ha hb).emit.width a b (span a b) ≤ 100000000000*a*b := by
  let h := span_spec ha hb
  have sz : span a b ≤ (span a b)^262144 := Nat.le_self_pow (by decide) _
  rw [Named.width]
  refine max_le (panelCode_spec h.2.1 h.2.2.1 h.1).2.2 ?_
  have z : a*b ≤ 100000000000*a*b :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
  apply le_trans _ z
  exact max_le (max_le le_rfl ((Nat.mul_le_mul_left b (sz.trans h.2.1)).trans_eq (mul_comm ..)))
    (Nat.mul_le_mul_left a (sz.trans h.2.2.1))

theorem panel_read :
    Tape.read (panel ha hb).tape = some (machine (panel ha hb).P) :=
  Named.loaded _

def price := trials a b + Masks.both (span a b) +
  (panel ha hb).visits * (128*(panel ha hb).bits)

def limit (r : ℕ) := search r + 2048*r^11 + 65536*(100000000000*r*r+1)^3

theorem price_bound (x : a ≤ r) (y : b ≤ r) : price ha hb ≤ limit r := by
  have w := (panel_bound ha hb).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 100000000000 x) y)
  apply Nat.add_le_add (Nat.add_le_add (trials_bound x)
    ((Masks.both_bound (span_spec ha hb).2.1).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x _))))
  apply (Nat.mul_le_mul (Named.visits_bound _ w)
    (Nat.mul_le_mul_left 128 (Named.bits_le _ w))).trans
  exact le_of_eq (by ring)

end Choice
end ThinMatmul.WordRAM.Flat
