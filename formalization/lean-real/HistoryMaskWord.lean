import HistoryMask

/-! Integer expression evaluator for all three residue tests.
At a leaf we charge the whole signed literal and at each internal node
the sum of both child sizes plus one. Each such size bounds both the
width of every intermediate integer and the number of scalar operations
in that subtree. Quadratic arithmetic on these integers therefore takes
at most a cubic expression in the size.
-/
set_option maxHeartbeats 900000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask

structure Word where
  val : ℤ
  size : ℕ
  small : val.natAbs ≤ 2^size

namespace Word
def put (x : ℤ) : Word := ⟨x,x.natAbs.log2+1,Nat.lt_log2_self.le⟩

theorem put_size {x : ℤ} {K : ℕ} (h : x.natAbs ≤ 2^K) : (put x).size ≤ K+1 := by
  refine Nat.succ_le_succ ?_
  by_cases z : x.natAbs = 0
  · rw [z]; exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr
    (h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

theorem broad (x y : Word) :
    x.val.natAbs + y.val.natAbs ≤ 2^(x.size+y.size+1) := by
  have a := x.small.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right x.size y.size) (n:=2))
  have b := y.small.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_left y.size x.size) (n:=2))
  rw [pow_succ]
  omega

def plus (x y : Word) : Word :=
  ⟨x.val+y.val,x.size+y.size+1,(Int.natAbs_add_le ..).trans (broad x y)⟩

def minus (x y : Word) : Word :=
  ⟨x.val-y.val,x.size+y.size+1,(Int.natAbs_sub_le ..).trans (broad x y)⟩

def times (x y : Word) : Word :=
  ⟨x.val*y.val,x.size+y.size+1,by
    rw [Int.natAbs_mul,pow_succ,pow_add]
    exact (Nat.mul_le_mul x.small y.small).trans (by omega)⟩

def quot (x y : Word) : Word :=
  ⟨x.val/y.val,x.size+y.size+1,
    ((Int.natAbs_ediv_le_natAbs ..).trans (Nat.le_add_right _ _)).trans (broad x y)⟩

def rem (x y : Word) : Word :=
  ⟨x.val%y.val,x.size+y.size+1,by
    refine Nat.le_trans ?_ (broad x y)
    by_cases hy : y.val = 0
    · simp [hy]
    have a := Int.emod_lt x.val hy
    have b := Int.emod_nonneg x.val hy
    omega⟩

def neg (x : Word) : Word := minus (put 0) x

def power (x : Word) : ℕ → Word
  | 0 => put 1
  | i+1 => times (power x i) x

theorem power_val (x : Word) (n : ℕ) : (power x n).val = x.val^n := by
  induction n with
  | zero => simp [power,put]
  | succ n ih => simp only [power,times,ih,pow_succ]

theorem power_size (x : Word) (n : ℕ) : (power x n).size = (x.size+1)*n+1 := by
  induction n with
  | zero => simp only [Nat.mul_zero]; rfl
  | succ n ih => simp only [power,times,ih]; ring

def held (B T x : Word) :=
  let k := quot (quot x T) B
  let v := rem (quot x T) B
  times (power B 2) (minus
    (times (minus (plus (times (put 2) x) (put 1))
      (times (plus (times (times (put 2) B) k) (put 1)) T)) v)
    (times (power v 2) T))

def readerY (B T y k h : Word) :=
  times (power B 2) (plus
    (times (plus (power h 2) (times h (plus (times (times (put 2) B) k) (put 1)))) T)
    (times (times (put 2) h) y))

def readerZ (B z h : Word) :=
  times (times (neg (power B 2)) h) (plus (times (put 2) z) (put 1))

theorem held_val (B T x : Word) : (held B T x).val = PackedDigit.held B.val T.val x.val := by
  simp only [held,times,minus,plus,power_val,quot,rem,put,PackedDigit.held]

theorem y_val (B T y k h : Word) :
    (readerY B T y k h).val = PackedDigit.readerY B.val T.val y.val k.val h.val := by
  simp only [readerY,times,plus,power_val,put,PackedDigit.readerY]

theorem z_val (B z h : Word) :
    (readerZ B z h).val = PackedDigit.readerZ B.val z.val h.val := by
  simp only [readerZ,neg,times,plus,minus,power_val,put,PackedDigit.readerZ,zero_sub]

variable {B T x k h : Word} {K : ℕ}
theorem held_size (hb : B.size ≤ K) (ht : T.size ≤ K) (hx : x.size ≤ K) :
    (held B T x).size ≤ 64*(K+1) := by
  simp only [held,times,minus,plus,power_size,quot,rem,show (put 2).size=2 by rfl,
    show (put 1).size=1 by rfl]
  omega

theorem y_size (hb : B.size ≤ K) (ht : T.size ≤ K) (hx : x.size ≤ K)
    (hk : k.size ≤ K) (hh : h.size ≤ K) :
    (readerY B T x k h).size ≤ 64*(K+1) := by
  simp only [readerY,times,plus,power_size,show (put 2).size=2 by rfl,
    show (put 1).size=1 by rfl]
  omega

theorem z_size (hb : B.size ≤ K) (hx : x.size ≤ K) (hh : h.size ≤ K) :
    (readerZ B x h).size ≤ 64*(K+1) := by
  simp only [readerZ,times,plus,neg,minus,power_size,show (put 2).size=2 by rfl,
    show (put 1).size=1 by rfl,show (put 0).size=1 by rfl]
  omega

end Word
end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
