import RamPolynomial
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Convert the finite packed time bound into a bound expressed in
the two binary logarithms of the output alphabet and the size scale. -/
namespace ThinMatmul.WordRAM
open Real Filter
open PackedRam (width width_bounds blocks blocks_bounds)
noncomputable section
variable {N Q R b ε : ℝ} {h d f s C p r : ℕ}

theorem time_log (hh : 0 < h) (budget : 2^(16*h) ≤ d*f)
    (hl : logb 2 N ≤ R*h) (hn : 1 < N) (hs : 0 < s)
    (upper : (s:ℝ) ≤ 2*logb 2 Q) (B : ℕ) :
    ((B*blocks (d*f*s) h:ℕ):ℝ) ≤
      (4*R*B)*((d:ℝ)*f*logb 2 Q/logb 2 N) := by
  have pos := Real.logb_pos (by norm_num : (1:ℝ)<2) hn
  have rp : 0 < R := pos_of_mul_pos_left (pos.trans_le hl) (by positivity)
  have hp : h ≤ d*f*s := by
    have q := (Nat.lt_two_pow_self (n:=h)).le.trans
      ((Nat.pow_le_pow_right (by decide) (by omega : h ≤ 16*h)).trans budget)
    exact q.trans (Nat.le_mul_of_pos_right _ hs)
  have nbound : blocks (d*f*s) h * h ≤ 2*(d*f*s) := by
    have := (blocks_bounds (d*f*s) hh).2
    omega
  have bound : (blocks (d*f*s) h:ℝ)*h ≤ 2*((d:ℝ)*f*s) := by exact_mod_cast nbound
  rw [← mul_div_assoc,le_div_iff₀ pos,Nat.cast_mul]
  calc
    _ ≤ B*(blocks (d*f*s) h:ℝ)*(R*h) := by gcongr
    _ = B*R*((blocks (d*f*s) h:ℝ)*h) := by ring
    _ ≤ B*R*(2*((d:ℝ)*f*s)) := by gcongr
    _ ≤ B*R*(2*((d:ℝ)*f*(2*logb 2 Q))) := by gcongr
    _ = _ := by ring

def volume {A : Type} [AddCommGroup A] (l : List (Digit A)) := (l.map Digit.m).prod

theorem volume_bounds {A : Type} [AddCommGroup A] (l : List (Digit A)) :
    0 < volume l ∧ volume l ≤ 2^lengthBits 0 l ∧ 2^lengthBits 0 l ≤ volume l*volume l := by
  induction l with
  | nil => simp [volume]
  | cons u l ih =>
    have r : volume (u::l) = u.m * volume l := by simp [volume]
    rw [r,len_cons,Digit.span,add_zero,pow_add,mul_mul_mul_comm u.m (volume l) u.m]
    obtain ⟨a,b⟩ := width_bounds u.large
    exact ⟨Nat.mul_pos u.positive ih.1,Nat.mul_le_mul a ih.2.1,Nat.mul_le_mul b ih.2.2⟩

theorem volume_log {A : Type} [AddCommGroup A] (l : List (Digit A)) :
    logb 2 (volume l : ℝ) ≤ lengthBits 0 l ∧
    (lengthBits 0 l : ℝ) ≤ 2*logb 2 (volume l : ℝ) := by
  obtain ⟨p,lo,hi⟩ := volume_bounds l
  constructor
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast]
    exact_mod_cast lo
  · rw [two_mul,← Real.logb_mul (x:=(volume l:ℝ)) (y:=(volume l:ℝ)) (by positivity) (by positivity),
      Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_natCast]
    exact_mod_cast hi

theorem field_log (hp : 2 ≤ p) (r : ℕ) :
    logb 2 ((p^r:ℕ):ℝ) ≤ r*(width p:ℝ) ∧
    (r:ℝ)*(width p:ℝ) ≤ 2*logb 2 ((p^r:ℕ):ℝ) := by
  have e : volume (Monic.digits hp r) = p^r := by
    have pm : ∀ i ∈ Monic.digits hp r, i.m = p := by
      simp [Monic.digits,layout,Monic.data,atLane]
    have q := List.map_congr_left (f:=Digit.m) (g:=fun _ => p) pm
    rw [volume,q,List.map_const',Monic.digits_len,List.prod_replicate]
  simpa only [e,Monic.digits_bits,Nat.cast_mul] using volume_log (Monic.digits hp r)

theorem bit_capacity (hn : 1 < N) (hl : logb 2 N ≤ R*h)
    (hs : (s:ℝ) ≤ 2*logb 2 Q) (hq : 0 < Q) (u : ℝ) (hu : 0 ≤ u)
    (fit : Q ≤ N^u) : s ≤ ⌈2*u*R⌉₊ * h := by
  have hQ := (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hq fit)
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by linarith : 0 < N)] at hQ
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  calc
    _ ≤ 2*(u*logb 2 N) := hs.trans (by gcongr)
    _ ≤ 2*(u*(R*h)) := by gcongr
    _ = 2*u*R*h := by ring
    _ ≤ _ := by gcongr;exact Nat.le_ceil _

end
end ThinMatmul.WordRAM
