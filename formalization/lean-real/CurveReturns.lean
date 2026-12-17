import CurveInterval

/-! The binomial factor of a single split is the mass at a mode times
(u/(u−1))^(2s−k). The midpoint estimate then gives cubic error. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open MultiState (Leg)
open ThinMatmul.Dyadic (Pair frac)
open Population (ell)
open SingleRun (radix)
open PackedHistory (Batch)
open Real (log)
open RealScores (logarithm)
open ZeroTilt (factor mass)
noncomputable section
variable {n s : ℕ} {T : Table s n} {q : Pair} {u : List Pair}
  {b : Batch}

def earned (i : Fin 3) (t : Tag) :=
  if t.1.held = i then log (factor t.1 t.2.1) else 0

theorem cancellation (b : Batch) (h : q.Valid) :
    log (factor b (q.u-1)) = log (mass b q.u) +
      (2*(b.s:ℝ)-b.k) * Gains.step logarithm (frac ℝ q) := by
  have u := h.1
  have m : 0 < q.u-1 := by omega
  have p : (0:ℝ) < q.u := by exact_mod_cast (show 0 < q.u by omega)
  have pos : 0 < b.M := PackedHistory.bin_pos b.fit
  have e : ZeroTilt.shrink q = (q.u:ℝ)/((q.u-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q.u),Nat.cast_one]; rfl
  rw [← ZeroTilt.length_change h,e,Real.log_div p.ne' (by positivity),factor,mass,
    Nat.sub_add_cancel (by omega : 1 ≤ q.u),Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow,Nat.cast_sub b.fit]
  ring

theorem step_limit (h : q.Valid) :
    |(2-frac ℝ q)*Gains.step logarithm (frac ℝ q)-2*frac ℝ q| ≤ 8*(frac ℝ q)^3 ∧
    0 ≤ Gains.step logarithm (frac ℝ q) ∧ Gains.step logarithm (frac ℝ q) ≤ 1 := by
  obtain ⟨p,small,_⟩ := Dyadic.frac_spec (K:=ℝ) h
  have e := Gains.midpoint_error logarithm p small (Dyadic.fine h)
  have eq := (Gains.W_spec p small).1
  have c := e.scale (show 0 ≤ 2-frac ℝ q by linarith)
  have x := h.1
  have a : 1 < (q.u:ℝ) := by exact_mod_cast x
  have v : 1 ≤ ZeroTilt.shrink q :=
    (one_le_div (by linarith : 0 < (q.u:ℝ)-1)).mpr (by linarith)
  have r : ZeroTilt.shrink q ≤ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < (q.u:ℝ)-1)).mpr
    linarith [show (2:ℝ) ≤ q.u by exact_mod_cast x]
  refine ⟨?_,by rw [← ZeroTilt.length_change h]; exact Real.log_nonneg v,?_⟩
  · have b := mul_nonneg p.le (show 0 ≤ (frac ℝ q)^3 by positivity)
    rw [abs_le]
    constructor <;> linarith only [eq,b,c.1,c.2]
  · rw [← ZeroTilt.length_change h]
    exact (Real.log_le_log (zero_lt_one.trans_le v) r).trans one_log

private theorem log_bit {x m : ℕ} (h : x+1 ≤ 2^m) : log ((x:ℝ)+1) ≤ m := by
  have e : (x:ℝ)+1 ≤ ((2^m:ℕ):ℝ) := by exact_mod_cast h
  have l := Real.log_le_log (by positivity : 0 < (x:ℝ)+1) e
  rw [RunLoans.binary] at l
  exact l.trans (mul_le_of_le_one_right (by positivity) one_log)

theorem small_log (h : b.s ≤ 2*n^5) : log ((b.s:ℝ)+1) ≤ 40*ell n := by
  have a := (SingleRun.alphabet n).1
  have r := (SingleRun.radix_size n).1
  have p : b.s+1 ≤ radix n := by omega
  have k := log_bit (x:=b.s) (m:=40*ell n) p
  rw [Nat.cast_mul,Nat.cast_ofNat] at k
  exact k

theorem batch_error (h : q.Valid) (size : b.s ≤ 2*n^5) (k : b.k = b.s/q.u) :
    |log (factor b (q.u-1)) - 2*frac ℝ q*b.s| ≤
      8*b.s*(frac ℝ q)^3 + 41*ell n := by
  obtain ⟨u,p⟩ := ZeroTilt.mass_bounds b h.1 k
  have l := Real.log_le_log (by positivity) u
  rw [Real.log_div (by norm_num) (by positivity),Real.log_one] at l
  have a := Real.log_nonpos (le_trans (by positivity) u) p
  obtain ⟨lim,hi,lo⟩ := step_limit h
  have v := lim
  rw [abs_le] at v
  have x := mul_le_mul_of_nonneg_left v.1 (Nat.cast_nonneg (α:=ℝ) b.s)
  have y := mul_le_mul_of_nonneg_left v.2 (Nat.cast_nonneg (α:=ℝ) b.s)
  obtain ⟨m,r⟩ := exchanged h b.s
  rw [← k] at m r
  have g := mul_le_mul_of_nonneg_right m hi
  have j := mul_le_mul_of_nonneg_right r hi
  have z : (1:ℝ) ≤ ell n := by exact_mod_cast Population.ell_pos n
  rw [cancellation b h,abs_le]
  constructor <;> linarith only [g,j,lo,x,y,l,a,z,small_log size]

end
end ThinMatmul.Aspect.Splits
