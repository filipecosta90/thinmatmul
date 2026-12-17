import StraightShrink

namespace ThinMatmul.Aspect
namespace Scale
open Real Filter ShortListScale
open Population (ell r mesh_size)
open BlockVariance (sigma)
noncomputable section
variable {n d : ℕ} {x K : ℝ}

def depth (K x : ℝ) (n : ℕ) := ⌈x/(2*(n+K*scale n))⌉₊

def outer (K : ℝ) (n d : ℕ) := 2*K*scale n*d

structure Data (K x : ℝ) (n d : ℕ) : Prop where
  choice : Choice x n
  exactDepth : d = depth K x n
  many : Φ n ≤ d
  upper : (d:ℝ) ≤ 8*psi x
  lower : x ≤ 2*n*(d:ℝ) + outer K n d
  excess : 2*n*(d:ℝ) + outer K n d ≤ x+4*d
  pos : 0 < outer K n d
  shrink : outer K n d ≤ x^(5/6:ℝ)

theorem Choice.data (h : Choice x n) (good : small K x) (hk : 0 < K) :
    Data K x n (depth K x n) := by
  let d := depth K x n
  obtain ⟨np,nx,nf⟩ := mass h.big h.le
  have npos : 0 < (n:ℝ) := by linarith
  have xp : 0 < x := by linarith
  have sp : 0 < K*scale n := mul_pos hk (by linarith [scale_one h.big])
  have bot : 0 < 2*(n+K*scale n) := by linarith
  have small := h.fits good
  have lo := (div_le_iff₀ bot).mp (show x/(2*(n+K*scale n)) ≤ (d:ℝ) from Nat.le_ceil _)
  have hi : (d:ℝ)* (2*(n+K*scale n)) ≤ x+2*(n+K*scale n) := by
    have eq := Nat.ceil_lt_add_one (show 0 ≤ x/(2*(n+K*scale n)) by positivity)
    apply (mul_le_mul_of_nonneg_right eq.le bot.le).trans
    rw [add_mul,div_mul_cancel₀ _ bot.ne',one_mul]
  have enough : 4*n*(Φ n:ℝ) ≤ x := h.le
  have many : Φ n ≤ d := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_right _ bot
    linarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) (Φ n))]
  have nd : (n:ℝ) ≤ d := nf.trans (Nat.cast_le.mpr many)
  have dp : (0:ℝ)<d := npos.trans_le nd
  have upper : (d:ℝ) ≤ x/n := by
    apply (le_div_iff₀ npos).mpr
    have high : (4:ℝ)*n ≤ x :=
      le_trans (le_mul_of_one_le_right (by positivity) (show 1 ≤ (Φ n:ℝ) by linarith)) enough
    nlinarith only [hi,mul_nonneg dp.le sp.le,high,small]
  exact ⟨h,rfl,many,upper.trans h.psi_size,by unfold outer; linarith,
    by unfold outer; change 2*n*(d:ℝ)+2*K*scale n*d ≤ x+4*d;linarith,
    by unfold outer;change 0 < 2*K*scale n*d;rw [mul_assoc (2:ℝ)];positivity,
    h.lowPower good hk upper⟩

theorem data_eventually (N : ℕ) (hk : 0 < K) :
    ∀ᶠ x : ℝ in atTop, ∃ n ≥ N, Data K x n (depth K x n) := by
  filter_upwards [choose N,eventually_log ((16*K)^30*8192^3)] with x choice h
  obtain ⟨n,hn,hc⟩ := choice
  exact ⟨n,hn,hc.data h hk⟩

end
end Scale
end ThinMatmul.Aspect
