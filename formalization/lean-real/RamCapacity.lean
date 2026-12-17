import RamField
import RamInteger

/-! Word widths can be fixed in advance for the entire family.
The width suffices both for the arithmetic chip and a linear number
of addresses in the total clock and output area. -/
namespace ThinMatmul.WordRAM
open Real Filter
open PackedRam (width width_bounds blocks blocks_bounds)
noncomputable section
variable {N Q R b ε : ℝ} {h d f s C p r : ℕ}

variable {A X Y : ℝ} {k L u v : ℕ}

def expBits (R X : ℝ) : ℕ := ⌈X*R⌉₊

theorem exp_capacity (hn : 1 < N) (hl : logb 2 N ≤ R*h) (hx : 0 ≤ X) :
    ⌈N^X⌉₊ ≤ 2^(expBits R X*h) := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,Nat.cast_mul,
    ← Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by linarith : 0 < N)]
  calc
    _ ≤ X*(R*h) := by gcongr
    _ = X*R*h := by ring
    _ ≤ _ := by gcongr;exact Nat.le_ceil _

theorem input_capacity (hn : 1 < N) (hl : logb 2 N ≤ R*h) (hx : 0 ≤ X)
    (hy : 0 ≤ Y) (su : (u:ℝ) ≤ N^X) (sv : (v:ℝ) ≤ N^Y) :
    u ≤ 2^((expBits R X + expBits R Y)*h) ∧ v ≤ 2^((expBits R X + expBits R Y)*h) := by
  have bound {k : ℕ} {x : ℝ} (hx : 0 ≤ x) (h₁ : (k:ℝ) ≤ N^x) :
      k ≤ 2^(expBits R x*h) :=
    (Nat.cast_le (α:=ℝ) |>.mp (h₁.trans (Nat.le_ceil _))).trans (exp_capacity hn hl hx)
  exact ⟨(bound hx su).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..))),
    (bound hy sv).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))⟩

def wordScale (R A b : ℝ) (C L : ℕ) :=
  4*C+8 + (L+1024) + (expBits R A + expBits R b)

structure Space (N R : ℝ) (C h d f k m : ℕ) : Prop where
  room : capacity h C ≤ 2^(m*h)
  addresses : k + 1024*(d*f) < 2^(m*h)
  lower : logb 2 N ≤ R*((m*h : ℕ):ℝ)
  upper : ((m*h:ℕ):ℝ) ≤ m*logb 2 N

theorem address_bound {τ : ℝ} (win : Window N b τ d f h)
    (ha : 0 ≤ A) (hb : 0 ≤ b)
    (row : d ≤ ⌈N^A⌉₊) (col : f ≤ ⌈N^b⌉₊) (limit : k ≤ L*(d*f)) (C : ℕ) :
    Space N (windowRatio b) C h d f k (wordScale (windowRatio b) A b C L) := by
  let R := windowRatio b
  have dmax := row.trans (exp_capacity win.hn win.hl ha)
  have fmax := col.trans (exp_capacity win.hn win.hl hb)
  have area := Nat.mul_le_mul dmax fmax
  rw [← pow_add,← add_mul] at area
  let m := wordScale R A b C L
  have hh := win.hh
  have grow : L+1024 < 2^((L+1024)*h) :=
    (Nat.lt_two_pow_self (n:=L+1024)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hh))
  refine ⟨Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by unfold wordScale;omega)),?_,?_,?_⟩
  · have t : 0 < 2^((expBits R A+expBits R b)*h) := Nat.two_pow_pos _
    refine (Nat.add_le_add_right limit (1024*(d*f))).trans_lt ?_
    rw [← add_mul]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ area)
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right grow t)
    rw [← pow_add,← add_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by unfold wordScale R;omega))
  · have hmul : (h:ℝ) ≤ ((m*h:ℕ):ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_left h (by unfold m wordScale;omega : 0 < m))
    have l : 0 < logb 2 N := Real.logb_pos (by norm_num) win.hn
    exact win.hl.trans (mul_le_mul_of_nonneg_left hmul
      (pos_of_mul_pos_left (l.trans_le win.hl) (by positivity)).le)
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left win.short (by positivity)

theorem block_price (hh : 0 < h) (hs : s ≤ C*h) (L : ℕ) (d f : ℕ) :
    L*blocks (d*f*s) h ≤ (L*C)*(d*f) := by
  rw [mul_assoc L]
  exact Nat.mul_le_mul_left L (PackedRam.blocks_min hh
    ((Nat.mul_le_mul_left (d*f) hs).trans (le_of_eq (by ac_rfl))))

end
end ThinMatmul.WordRAM
