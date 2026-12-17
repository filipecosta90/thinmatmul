import ResidueLayout

/-! Widen the ambient word by a fixed factor so that the uncompressed
input and output slots and their conversion clock also fit. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.WordRAM.ResidueLayout
open Real

theorem room {N e p r L h C w : ℕ} {X : ℝ} (hn : 2 ≤ N) (he : e ≤ N)
    (hp : 2 ≤ p) (hr : 0 < r) (hx : 0 ≤ X) (fit : ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X)
    (space : Space N (windowRatio 1) C h N N L w) :
    let k := 1 + expBits (windowRatio 1) (X+1)
    Space N (windowRatio 1) C h N N (clock N e r L + visits N e r) (k*w) ∧
      w*h ≤ k*w*h ∧ p < 2^(k*w*h) := by
  let k := 1 + expBits (windowRatio 1) (X+1)
  have n1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have np : 0 < (N:ℝ) := by linarith
  have long : ((2 * p^r:ℕ):ℝ) ≤ (N:ℝ)^(X+1) := by
    rw [Nat.cast_mul,rpow_add np,rpow_one,mul_comm]
    exact mul_le_mul fit (by exact_mod_cast hn) (by positivity) (by positivity)
  have qr : 2 * p^r ≤ 2^(expBits (windowRatio 1) (X+1)*(w*h)) :=
    (Nat.cast_le (α:=ℝ) |>.mp (long.trans (Nat.le_ceil _))).trans
      (exp_capacity n1 space.lower (show 0 ≤ X+1 by positivity))
  have rp : r ≤ p^r :=
    (Nat.lt_two_pow_self (n:=r)).le.trans (Nat.pow_le_pow_left hp r)
  have pm : p ≤ p^r := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < p) (show 1≤r by omega)
  have sz : visits N e r ≤ 3*(N*N)*r := by
    apply Nat.mul_le_mul_right
    have := Nat.mul_le_mul_left N he
    have := Nat.mul_le_mul_right N he
    omega
  have bound : (L+1024*(N*N))*(2*r) < 2^(k*w*h) := by
    unfold k
    rw [Nat.mul_assoc _ w h,Nat.add_mul 1 _ (w*h),one_mul,pow_add]
    exact (Nat.mul_lt_mul_of_pos_right space.addresses (show 0<2*r by omega)).trans_le
      (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 2 rp).trans qr))
  have high : w*h ≤ k*w*h := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (show 0 < k by unfold k;omega)
  refine ⟨⟨space.room.trans (Nat.pow_le_pow_right (by decide) high),?_,?_,?_⟩,high,?_⟩
  · refine lt_of_le_of_lt ?_ bound
    have a := Nat.le_mul_of_pos_right L hr
    have b := Nat.le_mul_of_pos_right (N*N) hr
    unfold clock
    linarith only [sz,a,b]
  · exact space.lower.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr high) (by norm_num [windowRatio,fraction]))
  · rw [Nat.mul_assoc,Nat.cast_mul,Nat.cast_mul _ w,mul_assoc]
    exact mul_le_mul_of_nonneg_left space.upper (Nat.cast_nonneg _)
  · have pos : 0 < p^r := by positivity
    have s : p < 2*p^r := by omega
    have u : expBits (windowRatio 1) (X+1)*(w*h) ≤ k*w*h := by
      rw [Nat.mul_assoc _ w h]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
    exact (s.trans_le qr).trans_le (Nat.pow_le_pow_right (by decide) u)

open Filter PackedRam

/-- A fixed logarithmic word size suffices for both layouts.
The original packed subprogram continues to use w*h bits. -/
theorem d_one {β X : ℝ} (low : 0 ≤ β) (gap : β < 1/2) (hx : 0 ≤ X) :
    ∃ (src : Supplier) (D t C w wide : ℕ) (U : ℝ), 0 < t ∧ src.Registered ∧ 0 ≤ U ∧
      ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^β →
      let h := measured N N
      ∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
        ∃ L : ℕ, Space N (windowRatio 1) C h N N L w ∧ w*h ≤ wide*h ∧ p < 2^(wide*h) ∧
          Space N (windowRatio 1) C h N N (clock N e r L + visits N e r) wide ∧
          (clock N e r L:ℝ) ≤ U*(N:ℝ)^2*r ∧
          U*(N:ℝ)^2*r ≤ U*X*(N:ℝ)^2*logb 2 N ∧
          (let gen := src.middle.backend;
            Correct gen.issue p r (2^(w*h)) h C D t N e N ∧
            PolynomialRun gen.issue hp r (2^(w*h)) h C D t N e N 1 L ∧
            gen.Paid (Monic.digits_valid hp r) (2^(w*h)) h C D t N e N src.data.bill
              (Monic.prepare r) L) := by
  obtain ⟨src,D,t,C,w,U,pos,ok,pu,run⟩ := coefficient_time low gap hx
  refine ⟨src,D,t,C,w,(1+expBits (windowRatio 1) (X+1))*w,U,pos,ok,pu,?_⟩
  filter_upwards [run,eventually_ge_atTop 2] with N step hn
  intro e he bound _h p r hp hr fit
  obtain ⟨L,space,paid,d,code⟩ := step e he bound p r hp hr fit
  have ne : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have small : (e:ℝ) ≤ N := bound.trans ((rpow_le_rpow_of_exponent_le ne
    (show β ≤ 1 by linarith)).trans_eq (rpow_one _))
  obtain ⟨sp,hw,modulus⟩ := room hn (Nat.cast_le.mp small) hp hr hx fit space
  exact ⟨L,space,hw,modulus,sp,paid,d,code⟩

end ThinMatmul.WordRAM.ResidueLayout
