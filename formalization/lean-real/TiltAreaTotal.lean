import TiltAreaRuns
import TiltAreaBits

/-! Quantitative first-leg bound for arbitrary allowed tilt and all
three financed runs. The choice of roots and the history are the
actual ones used by the adaptive trace. -/

set_option autoImplicit false

namespace ThinMatmul.RunLoans
open Real SingleRun
open Population (r ell)
open ShortListScale (Φ)
open BudgetTransfer (actualCopies)
noncomputable section
variable {n d K I : ℕ} {z : Adaptive}

private theorem tilt_spare {M : ℕ} (a : Three n d M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hk : 10504 ≤ K) :
    0 < Spare.reserved n d * Spare.start K n d ∧
      Spare.reserved n d * Spare.start K n d ≤ 2 * Spare.initial K n d := by
  obtain ⟨_,lo,up,_⟩ := Spare.three_runs a hn hm hd hu hk
  have pos := Nat.two_pow_pos (d*(r n*ell n)*ell n)
  refine ⟨(Nat.two_pow_pos _).trans_le lo,Nat.le_of_mul_le_mul_left (up.trans ?_) pos⟩
  rw [← Nat.mul_assoc _ 2 (Spare.initial K n d)]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem tilt_log_spare {H A : ℕ} (p : 0 < H) (h : H ≤ 2*A) :
    log (H:ℝ) ≤ log (A:ℝ) + 1 := by
  have pos : 0 < A := by omega
  have e := log_le_log (by positivity : (0:ℝ) < H) (by exact_mod_cast h : (H:ℝ) ≤ 2*A)
  rw [log_mul (by norm_num) (by positivity)] at e
  linarith only [e,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem tilt_log_area {X Y : ℕ} (u : 0 < I) (x : 0 < X) (y : 0 < Y) :
    log ((I*X*Y:ℕ):ℝ) = area I X Y := by
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),area]

private theorem tilt_phi_one (hn : 513 ≤ n) : 1 ≤ Φ n := by
  have : 0 < BlockVariance.sigma n := by have := (BlockVariance.parameters hn).1; omega
  exact Nat.mul_pos (by omega : 0 < n) this

private theorem tilt_log_initial (hn : 513 ≤ n)
    (ok : 0 < Spare.reserved n d * Spare.start K n d)
    (le : Spare.reserved n d * Spare.start K n d ≤ 2 * Spare.initial K n d) :
    log (initialSlots K n d:ℝ) ≤
      area (Spare.initial K n d) (2^(K*d)) (2^(K*d)) + 2*(d:ℝ)*(n*log 2) + (Φ n:ℝ) := by
  rw [initialSlots, tilt_log_area ok (Nat.two_pow_pos _) (Nat.two_pow_pos _),area,area,
    binary,binary,binary]
  have h := tilt_log_spare ok le
  push_cast at h ⊢
  linarith only [h,(by exact_mod_cast tilt_phi_one hn : (1:ℝ) ≤ Φ n)]


theorem tilt_area (hn : 513 ≤ n) (hd : Φ n ≤ d) (hu : d ≤ n^5) (hk : 10504 ≤ K)
    (dots : CoreResult K (Adaptive.traces hn d z))
    (fs : ∀ i, (plans (Adaptive.traces hn d z) i).financed 29 K n d) :
    let a := Adaptive.traces hn d z
    0 < finalArea K a ∧
    log ((initialSlots K n d:ℝ)/(finalArea K a:ℝ)) ≤ 10000*(Φ n:ℝ) +
      2*(d:ℝ)/n*((z.M n:ℝ)^2*log 2 + 9*z.M n) ∧
    initialSlots K n d ≤ 2^(tiltBits n d (z.M n))*finalArea K a := by
  let a := Adaptive.traces hn d z
  have hn' : 257 ≤ n := by omega
  have hd' : n*r n*ell n ≤ d := by rw [Nat.mul_assoc]; exact hd
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size hn').1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd')
  have floor : 2^(21008*d*(r n*ell n)*ell n) ≤ Spare.initial K n d :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega))))
  obtain ⟨fit,loss⟩ := initial_copies a hn' (z.hm n) hd' hu floor
  have bound := tilt_exact_area hn' (z.hm n) nd hu (exact_tilt_traces hn d z) fit fs
  have p : 0 < actualCopies K a := by
    have hpos := (Nat.two_pow_pos _).trans_le (floor.trans loss)
    exact Nat.pos_of_mul_pos_left hpos
  have siz : 0 < finalArea K a := Nat.mul_pos (Nat.mul_pos p dots.1.xp) dots.1.yp
  obtain ⟨ok,le⟩ := tilt_spare (K:=K) a hn' (z.hm n) hd' hu (by omega)
  have start : 0 < initialSlots K n d :=
    Nat.mul_pos (Nat.mul_pos ok (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have bound' : area (Spare.initial K n d) (2^(K*d)) (2^(K*d)) + 2*(d:ℝ)*(n*log 2) ≤
      log (finalArea K a:ℝ) + 9990*(Φ n:ℝ) +
        2*(d:ℝ)/n*((z.M n:ℝ)^2*log 2 + 9*z.M n) := by
    rw [finalArea,tilt_log_area p dots.1.xp dots.1.yp]
    exact bound
  have diff : log (initialSlots K n d:ℝ) - log (finalArea K a:ℝ) ≤
      10000*(Φ n:ℝ) + 2*(d:ℝ)/n*((z.M n:ℝ)^2*log 2 + 9*z.M n) := by
    linarith only [bound',tilt_log_initial hn ok le,Nat.cast_nonneg (α:=ℝ) (Φ n)]
  refine ⟨siz,?_,?_⟩
  · rw [log_div (by positivity) (by positivity)]
    exact diff
  · suffices (initialSlots K n d:ℝ) ≤ ((2^(tiltBits n d (z.M n)):ℕ):ℝ)*(finalArea K a:ℝ) by
      exact_mod_cast this
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),binary]
    linarith only [diff,tilt_price (show 0 < n by omega) d (z.M n)]


theorem tilt_padded {M R : ℕ} {a : Three n d M} (hn : 513 ≤ n) (hu : d ≤ n^5)
    (hr : n^20 * R ≤ (n^20+1) * 2^n)
    (h : initialSlots K n d ≤ 2^(tiltBits n d M)*finalArea K a) :
    paddedSlots K n d R ≤ 2^(tiltBits n d M+2*Φ n)*finalArea K a := by
  refine (padding hn hu hr).trans ((Nat.mul_le_mul_left _ h).trans ?_)
  rw [← mul_assoc,show (4:ℕ) = 2^2 by decide,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by have := tilt_phi_one hn; omega))

end
end ThinMatmul.RunLoans
