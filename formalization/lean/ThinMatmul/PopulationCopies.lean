import ThinMatmul.PopulationJob

/-!
Whole copy groups and the convolution retention factor. The larger
of the two input lengths is exactly 2^k times the smaller. If j≤2^k
then all j convolutions in a batch cost at most one natural unit in
the first dimension, independent of which input is larger.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic Interpolate BatchCanonical
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {s n k j d I V : Nat} {J : Job}

def large (n k : Nat) (r : Bool) := if r then outputLength n k r else 2^n
def small (n k : Nat) (r : Bool) := if r then 2^n else outputLength n k r
def order (n k : Nat) (r : Bool) := 2^n + outputLength n k r - 1

theorem lengths (hk : k ≤ n) (r : Bool) :
    0 < small n k r ∧ large n k r = 2^k*small n k r ∧
    order n k r = large n k r + small n k r - 1 := by
  cases r
  · simp only [small,large,order,outputLength,Bool.false_eq_true,ite_false]
    rw [← Nat.pow_add,Nat.add_sub_of_le hk]
    exact ⟨Nat.pow_pos (by decide),rfl,trivial⟩
  · simp only [small,large,order,outputLength,ite_true]
    rw [Nat.pow_add,Nat.mul_comm]
    exact ⟨Nat.pow_pos (by decide),rfl,by omega⟩

theorem order_range (hk : k ≤ n) (r : Bool) :
    0 < large n k r ∧ large n k r ≤ order n k r ∧ order n k r ≤ 2^(n+k+1) := by
  obtain ⟨hs,h,hp⟩ := lengths hk r
  have b : small n k r ≤ large n k r := by
    rw [h]
    simpa using Nat.mul_le_mul_right (small n k r) (show 1 ≤ 2^k by exact Nat.pow_pos (by decide))
  have e : large n k r ≤ 2^(n+k) := by
    cases r
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact Nat.le_refl _
  rw [Nat.pow_succ]
  omega

theorem large_log (L : Log K) (n k : Nat) (r : Bool) :
    L.ln (large n k r:K) = (n:K)*L.ln 2 + if r then (k:K)*L.ln 2 else 0 := by
  cases r
  · simp only [large,Bool.false_eq_true,ite_false]
    rw [log_binary]
    grind
  · simp only [large,outputLength,ite_true]
    rw [log_binary,Semiring.natCast_add,Semiring.right_distrib]

theorem convolution_gap (L : Log K) (hk : k ≤ n) (hj : j ≤ 2^k) (r : Bool) :
    let gap := (j:K)*(L.ln (order n k r:K)-L.ln (large n k r:K))
    0 ≤ gap ∧ gap ≤ 1 := by
  obtain ⟨hs,h,hp⟩ := lengths hk r
  obtain ⟨hb,hb',_⟩ := order_range hk r
  have hp₀ := cast_pos (K:=K) (Nat.lt_of_lt_of_le hb hb')
  have hb₀ := cast_pos (K:=K) hb
  have hmono := log_mono L hb₀ (cast_le hb')
  have hj₀ : (0:K) ≤ j := natCast_nonneg
  refine ⟨mul_nonneg hj₀ (by grind),?_⟩
  have he : j * order n k r ≤ j * large n k r + large n k r := by
    apply Nat.le_trans (Nat.mul_le_mul_left j (show order n k r ≤ large n k r+small n k r by omega))
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right _ hj) (Nat.le_of_eq h.symm)) _
  have hs' := cast_le (K:=K) he
  rw [Semiring.natCast_add,Semiring.natCast_mul,Semiring.natCast_mul] at hs'
  have hu := L.upper _ (div_pos hp₀ hb₀)
  rw [L.quotient _ _ hp₀ hb₀] at hu
  apply Std.le_trans (mul_le_mul_of_nonneg_left hu hj₀)
  apply cancel_le hb₀
  rw [show (j:K)*((order n k r:K)/(large n k r:K)-1)*large n k r =
    (j:K)*order n k r-j*large n k r by grind]
  grind

theorem Job.digits_bound (J : Job) (hn : 0 < n) (hs : J.size ≤ d) :
    n*J.digits n ≤ 2*d ∧ J.digits n ≤ 2*d := by
  have h := Nat.le_trans (digits_le J.word n) (Nat.mul_le_mul_left 2 hs)
  exact ⟨h,Nat.le_trans (by simpa [Job.digits] using Nat.mul_le_mul_right (J.digits n) hn) h⟩

theorem copy_positive (J : Job) (hk : k ≤ n) : 0 < J.copyNeed n k := by
  have h := order_range hk J.reads
  exact Nat.mul_pos (T_bounds _ _ _).1 (Nat.pow_pos (Nat.lt_of_lt_of_le h.1 h.2.1))

theorem test_log (L : Log K) (hn : 0 < n) (hk : k ≤ n) (hs : J.size ≤ n^8) :
    let T₀ := T (J.digits n) (2^n) (outputLength n k J.reads)
    0 ≤ L.ln (T₀:K) ∧ L.ln (T₀:K) ≤ 165*(n:K)*L.ln 2 := by
  have size : outputLength n k J.reads ≤ 2^(21*n) := by
    apply Nat.pow_le_pow_right (by decide)
    split <;> omega
  have h := copy_growth hn hs size J.word
  have lo := (T_bounds (J.digits n) (2^n) (outputLength n k J.reads)).1
  have hi := log_mono L (cast_pos lo) (cast_le h)
  rw [log_binary,Semiring.natCast_mul,show ((165:Nat):K) = 165 by grind] at hi
  exact ⟨log_nat_nonneg L lo,hi⟩

theorem copy_need_log (L : Log K) (J : Job) (hk : k ≤ n) :
    L.ln (J.copyNeed n k:K) = L.ln (T (J.digits n) (2^n) (outputLength n k J.reads):K)
      + (J.digits n:K)*L.ln (order n k J.reads:K) := by
  have h := order_range hk J.reads
  have ho := Nat.lt_of_lt_of_le h.1 h.2.1
  have ht := (T_bounds (J.digits n) (2^n) (outputLength n k J.reads)).1
  unfold Job.copyNeed
  change L.ln ((T _ _ _ * order n k J.reads ^ J.digits n:Nat):K) = _
  rw [Semiring.natCast_mul,log_mul L (cast_pos ht) (cast_pos (Nat.pow_pos ho)),log_nat_pow L ho]

def copySlack (L : Log K) (n : Nat) := L.ln 2 + 165*(n:K)*L.ln 2 + 1
def extra (L : Log K) (J : Job) (n k : Nat) :=
  if J.reads then (J.digits n:K)*((k:K)*L.ln 2) else 0

theorem copy_loss (L : Log K) (hn : 0 < n) (hk : k ≤ n) (hs : J.size ≤ n^8)
    (hj : J.digits n ≤ 2^k) (fit : J.copyNeed n k ≤ I) :
    0 < J.copies n k I ∧
    let loss := L.ln (I:K) - L.ln (J.copies n k I:K) - extra L J n k
    0 ≤ loss ∧ loss ≤ copySlack L n := by
  have hp := copy_positive J hk
  obtain ⟨hq,lo,hi⟩ := log_floor L hp fit
  have hb : 0 < (2^n)^J.digits n := Nat.pow_pos (Nat.pow_pos (by decide))
  have e : L.ln (J.copies n k I:K) = (J.digits n:K)*((n:K)*L.ln 2)+
      L.ln ((I / J.copyNeed n k:Nat):K) := by
    change L.ln (((2^n)^J.digits n * (I / J.copyNeed n k):Nat):K) = _
    rw [Semiring.natCast_mul, log_mul L (cast_pos hb) (cast_pos hq),
      log_nat_pow L (Nat.pow_pos (by decide)), log_binary]
  have t := test_log L hn hk hs
  have g := convolution_gap L hk hj J.reads
  dsimp only at t g
  rw [large_log, mul_sub,Semiring.left_distrib] at g
  rw [copy_need_log L J hk] at lo hi
  refine ⟨Nat.mul_pos hb hq,?_⟩
  dsimp only
  rw [e,extra,copySlack]
  cases h : J.reads <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at * <;> grind

end ThinMatmul.Population
