import StraightFamily
import ShortListScale

namespace ThinMatmul.Aspect
namespace Scale
open Real Filter ShortListScale
open Population (ell r mesh_size)
open BlockVariance (sigma)
noncomputable section
variable {n d : ℕ} {x K : ℝ}

def room (x : ℝ) (n : ℕ) := 4*(n:ℝ)*Φ n ≤ x

structure Choice (x : ℝ) (n : ℕ) : Prop where
  big : 513 ≤ n
  le : room x n
  next : ¬room x (n+1)

theorem mass (hn : 513 ≤ n) (hx : room x n) :
    2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ x ∧ (n:ℝ) ≤ (Φ n:ℝ) := by
  have np : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hp : (n:ℝ) ≤ (Φ n:ℝ) := by
    exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (by
      have := (BlockVariance.parameters hn).1
      omega))
  unfold room at hx
  exact ⟨np,by nlinarith,hp⟩

theorem choose (N : ℕ) : ∀ᶠ x : ℝ in atTop, ∃ n ≥ N, Choice x n := by
  classical
  let m := max 513 N
  filter_upwards [eventually_ge_atTop (4*(m:ℝ)*Φ m)] with x fit
  let n := Nat.findGreatest (room x) ⌊x⌋₊
  have em := Nat.le_floor (mass (n:=m) (by unfold m;omega) fit).2.1
  have h : m ≤ n := Nat.le_findGreatest em (show room x m from fit)
  have big : 513 ≤ n := le_trans (le_max_left ..) h
  refine ⟨n,le_trans (le_max_right ..) h,big,Nat.findGreatest_spec em (show room x m from fit),?_⟩
  intro high
  have l := Nat.le_floor (mass (n:=n+1) (by omega) high).2.1
  have : n+1 ≤ n := Nat.le_findGreatest l high
  omega

theorem log_bound (hn : 2 ≤ n) (hx : 2 ≤ x) (size : ((n-1:ℕ):ℝ) ≤ x) :
    (ell n : ℝ) ≤ 2*logb 2 x := by
  have xp : 0 < x := by linarith
  have one : 1 ≤ logb 2 x := log_ge hx
  have small : ((n-1).log2:ℝ) ≤ logb 2 x := by
    apply (le_logb_iff_rpow_le (by norm_num) xp).mpr
    rw [Real.rpow_natCast]
    apply le_trans _ size
    exact_mod_cast Nat.log2_self_le (by omega : n-1 ≠ 0)
  unfold ell
  push_cast
  linarith

namespace Choice

theorem nx (h : Choice x n) : (n:ℝ) ≤ x := (mass h.big h.le).2.1

theorem two (h : Choice x n) : 2 ≤ x := (mass h.big h.le).1.trans h.nx

theorem next_mass (h : Choice x n) :
    x^2 ≤ 8192*(n:ℝ)^5*(logb 2 x)^2 := by
  have hn := h.big
  have next := le_of_not_ge h.next
  have p := (mass hn h.le).1
  have u : ((n+1:ℕ):ℝ) ≤ 2*n := by push_cast; linarith
  have log := log_bound (n := n+1) (by omega) h.two (by simpa using h.nx)
  have root : (r (n+1):ℝ)^2 ≤ 8*n := by
    have e : (r (n+1):ℝ)^2 ≤ 4*((n+1:ℕ):ℝ) := by
      rw [sq]
      exact_mod_cast (mesh_size (by omega : 257 ≤ n+1)).2.2
    linarith
  have v : x ≤ 4*(2*n)^2*(r (n+1):ℝ)*(2*logb 2 x) := by
    apply le_trans next
    rw [Φ,sigma,Nat.cast_mul,Nat.cast_mul]
    have e := pow_le_pow_left₀ (Nat.cast_nonneg _) u 2
    calc
      _ = 4*((n+1:ℕ):ℝ)^2*(r (n+1):ℝ)*ell (n+1) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left e (by norm_num)) (by positivity)) log
        (by positivity) (by positivity)
  calc
    _ ≤ (4*(2*n)^2*(r (n+1):ℝ)*(2*logb 2 x))^2 := pow_le_pow_left₀ (by linarith [h.two]) v 2
    _ = (4*(2*(n:ℝ))^2*(2*logb 2 x))^2*(r (n+1):ℝ)^2 := by ring
    _ ≤ (4*(2*(n:ℝ))^2*(2*logb 2 x))^2*(8*n) :=
      mul_le_mul_of_nonneg_left root (sq_nonneg _)
    _ = _ := by ring

theorem psi_size (h : Choice x n) : x/(n:ℝ) ≤ 8*psi x := by
  have np : (0:ℝ) < n := by linarith [(mass h.big h.le).1]
  have xp : 0 < x := by linarith [h.two]
  have hp := log_ge h.two
  have alt : logb 2 x ≤ logb 2 (2+x) := Real.logb_le_logb_of_le (by norm_num) xp (by linarith)
  have lg : 0 ≤ logb 2 (2+x) := by linarith
  have pow : psi x ^ 5 = x^3*(logb 2 (2+x))^2 := by
    unfold psi
    rw [mul_pow,← Real.rpow_mul_natCast xp.le,← Real.rpow_mul_natCast lg]
    norm_num
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (mul_nonneg (by norm_num) (psi_nonneg xp.le))
  rw [div_pow,mul_pow,pow,div_le_iff₀ (by positivity)]
  have w := h.next_mass.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ logb 2 x) alt 2) (by positivity))
  have e := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ x^3)
  nlinarith only [e,show 0 ≤ (n:ℝ)^5 * x^3 * (logb 2 (2+x))^2 by positivity]

end Choice
end
end Scale
end ThinMatmul.Aspect
