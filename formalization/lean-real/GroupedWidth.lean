import ThinMatmul.GroupedVectorTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Matrix.Mul

/-!
# Section 3 from one application of the grouping step

Only the one-vector specialization at the end of the first step of
Appendix I is an input. The parameter n is chosen before the field
and size. A call to a wider rectangular circuit is cropped using only wiring.
-/
namespace ThinMatmul.GroupedWidth
open GroupedRect Filter Topology
universe u
variable {K : Type u} [Field K] {N k m n : ℕ} {β A c : ℝ}

/-- A grouped circuit with a choice of output columns, or an ordinary
dot product for each output coordinate. -/
inductive Program (K : Type u) [Field K] (N m : ℕ) : Type (u+1)
  | crop {k : ℕ} (fit : m ≤ k) (P : BlockProgram K N N k)
  | direct

namespace Program
def products : Program K N m → ℕ
  | .crop _ P => P.products
  | .direct => N^2*m

def work : Program K N m → ℕ
  | .crop _ P => P.work
  | .direct => 2*(N^2*m)

def pad (Y : Matrix (Fin N) (Fin m) K) (i : Fin N) (j : Fin k) :=
  if h : j.val < m then Y i ⟨j.val,h⟩ else 0

def run (C : Program K N m) (X : Matrix (Fin N) (Fin N) K)
    (Y : Matrix (Fin N) (Fin m) K) : Matrix (Fin N) (Fin m) K :=
  match C with
  | .crop fit P => fun i j => P.eval X (pad Y) i (j.castLE fit)
  | .direct => fun i j => ((List.finRange N).map (fun t => X i t * Y t j)).sum

def Correct (C : Program K N m) :=
  ∀ (X : Matrix (Fin N) (Fin N) K) (Y : Matrix (Fin N) (Fin m) K), C.run X Y = X * Y

theorem direct_correct : (direct : Program K N m).Correct := by
  intro X Y
  funext i j
  rw [Matrix.mul_apply]
  change ((List.finRange N).map (fun t => X i t * Y t j)).sum = _
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem crop_correct (fit : m ≤ k) (P : BlockProgram K N N k) (ok : P.Correct) :
    (crop fit P).Correct := by
  intro X Y
  rw [← direct_correct X Y]
  funext i j
  change P.eval X (pad Y) i (j.castLE fit) = _
  erw [ok]
  simp only [ScanCircuit.sumOn,pad,Fin.val_castLE,j.isLt,↓reduceDIte]
  rfl

end Program

noncomputable section
open Real

def overhead (n : ℕ) := (logb 2 n)^2 / √(n:ℝ)
def loss (A : ℝ) (n : ℕ) := 2*A*overhead n

theorem overhead_zero : Tendsto overhead atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have t := (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (log 2 ^ 2)
  rw [zero_div] at t
  refine t.congr fun n => ?_
  simp only [Function.comp_apply,overhead,logb,sqrt_eq_rpow,Real.rpow_two]
  ring

theorem loss_zero (A : ℝ) : Tendsto (loss A) atTop (𝓝 0) := by
  unfold loss
  simpa only [mul_zero] using overhead_zero.const_mul (2*A)

theorem choose_parameter (A : ℝ) (hβ : β < 1/2) (start : ℕ) :
    ∃ n : ℕ, start ≤ n ∧ 2 ≤ n ∧ loss A n < 1/2-β := by
  have h := (loss_zero A).eventually (gt_mem_nhds (sub_pos.mpr hβ))
  exact ((eventually_ge_atTop start).and ((eventually_ge_atTop 2).and h)).exists

theorem absorb (hn : 2 ≤ n) : 1/(n:ℝ) ≤ overhead n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have one : (1:ℝ) ≤ logb 2 n :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr (by rwa [Real.rpow_one])
  unfold overhead
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have base : √(n:ℝ) ≤ n := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [one_mul]
  exact base.trans (le_mul_of_one_le_left (by positivity) (by nlinarith))

/-- Section 3's width estimate from the two logarithmic estimates
for y = log₂ H and the grouped width k. -/
theorem width_lower (hN : 2 ≤ N) (hn : 2 ≤ n) (hA : 0 ≤ A) (hk : 0 < k) {y : ℝ}
    (outer : y ≤ A * overhead n * logb 2 N)
    (wide : (logb 2 N-y)/2 - A * logb 2 N / n ≤ logb 2 k) :
    (N:ℝ)^(1/2 - 2*A*overhead n) ≤ k := by
  have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have nonneg := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  have le : logb 2 N * (1/2 - 2*A*overhead n) ≤ logb 2 k := by
    have h := mul_le_mul_of_nonneg_left (absorb hn) (mul_nonneg hA nonneg)
    have z := mul_nonneg (mul_nonneg hA (show 0 ≤ overhead n from
      (by positivity : 0 ≤ 1/(n:ℝ)).trans (absorb hn))) nonneg
    rw [div_eq_mul_inv] at h
    rw [div_eq_mul_inv (A * logb 2 N)] at wide
    linarith
  have hit := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast hk : (0:ℝ) < k)).mp le
  rwa [Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) pos] at hit

def OneStep (start : ℕ) (A C c : ℝ) (Φ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, start ≤ n → 2 ≤ n → ∀ N : ℕ, 2 ≤ N → 3*n*Φ n ≤ logb 2 N →
    ∃ (k : ℕ) (y : ℝ), 0 < k ∧ y ≤ A*overhead n*logb 2 N ∧
      (logb 2 N-y)/2 - A*logb 2 N/n ≤ logb 2 k ∧
      ∀ (K : Type u) [Field K], ∃ P : BlockProgram K N N k, P.Correct ∧
        (P.work:ℝ) ≤ (N:ℝ)^2 * 2^(C*Φ n) ∧
        (P.products:ℝ) ≤ (N:ℝ)^2 * (1+2^(C*Φ n-c*logb 2 N/(n:ℝ)^3))

theorem exponent_identity (c D : ℝ) (n : ℕ) (hN : 2 ≤ N) :
    (2:ℝ)^(D-c*logb 2 N/(n:ℝ)^3) =
      (2:ℝ)^D * (N:ℝ)^(-(c/(n:ℝ)^3)) := by
  have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [show D-c*logb 2 N/(n:ℝ)^3 = D+logb 2 N * (-(c/(n:ℝ)^3)) by ring,
    Real.rpow_add (by norm_num),Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) pos]

theorem direct_cost {M W R saving : ℝ} (hN : 2 ≤ N) (hm : m ≤ N)
    (large : (N:ℝ) ≤ M) (work : 2*M ≤ W) (price : M^(1+saving) ≤ R) (pos : 0 < saving) :
    let p := (Program.direct : Program K N m)
    (p.work:ℝ) ≤ W * (N:ℝ)^2 ∧
      (p.products:ℝ) ≤ (N:ℝ)^2 * (1+R*(N:ℝ)^(-saving)) := by
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have mn : (m:ℝ) ≤ N := by exact_mod_cast hm
  simp only [Program.work,Program.products,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  constructor
  · rw [show 2*((N:ℝ)^2*m) = (2*m)*(N:ℝ)^2 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have le := (Real.rpow_le_rpow np.le large (by linarith : 0 ≤ 1+saving)).trans price
    have h := mul_le_mul_of_nonneg_right le (Real.rpow_nonneg np.le (-saving))
    rw [← Real.rpow_add np,show 1+saving + -saving = 1 by ring,Real.rpow_one] at h
    linarith

/-- Uniform in both matrix size and the coefficient field. All
information about the arithmetic construction enters through step. -/
theorem fixed_width {start : ℕ} {C : ℝ} {Φ : ℕ → ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (step : OneStep.{u} start A C c Φ)
    (hβ : β < 1/2) :
    ∃ (n W R : ℕ), start ≤ n ∧ 2 ≤ n ∧ 0 < c/(n:ℝ)^3 ∧
    ∀ (K : Type u) [Field K] (N : ℕ), 2 ≤ N →
      ∃ p : Program K N ⌊(N:ℝ)^β⌋₊, p.Correct ∧
        p.work ≤ W*N^2 ∧
        (p.products:ℝ) ≤ (N:ℝ)^2 * (1+R*(N:ℝ)^(-(c/(n:ℝ)^3))) := by
  obtain ⟨n,init,hn,small⟩ := choose_parameter A hβ start
  let M := (2:ℝ)^(3*n*Φ n)
  let B := (2:ℝ)^(C*Φ n)
  let saving := c/(n:ℝ)^3
  have pos : 0 < saving := by unfold saving; positivity
  let W := ⌈max B (2*M)⌉₊
  let R := ⌈max B (M^(1+saving))⌉₊
  have work : max B (2*M) ≤ (W:ℝ) := Nat.le_ceil _
  have price : max B (M^(1+saving)) ≤ (R:ℝ) := Nat.le_ceil _
  refine ⟨n,W,R,init,hn,pos,?_⟩
  intro K _ N hN
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  by_cases large : 3*n*Φ n ≤ logb 2 N
  · obtain ⟨k,y,hk,outer,wide,build⟩ := step n init hn N hN large
    obtain ⟨p,ok,hw,hp⟩ := build K
    have fit : ⌊(N:ℝ)^β⌋₊ ≤ k := Nat.floor_le_of_le
      ((Real.rpow_le_rpow_of_exponent_le n1 (show β ≤ 1/2 - 2*A*overhead n by
        unfold loss at small; linarith)).trans (width_lower hN hn hA hk outer wide))
    refine ⟨.crop fit p,Program.crop_correct fit p ok,?_,?_⟩
    · have le := hw.trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans work) (sq_nonneg _))
      rw [mul_comm] at le
      change p.work ≤ _
      exact_mod_cast le
    · rw [exponent_identity c (C*Φ n) n hN] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans price)
          (by positivity)) _) (sq_nonneg _))
  · have upper : (N:ℝ) ≤ M := le_of_not_ge fun h => large
      ((Real.le_logb_iff_rpow_le (by norm_num) np).mpr h)
    have fit : ⌊(N:ℝ)^β⌋₊ ≤ N := Nat.floor_le_of_le
      ((Real.rpow_le_rpow_of_exponent_le n1 (show β ≤ 1 by linarith)).trans
        (Real.rpow_one _).le)
    obtain ⟨hw,hp⟩ := direct_cost (K := K) hN fit upper
      ((le_max_right _ _).trans work) ((le_max_right _ _).trans price) pos
    exact ⟨.direct,Program.direct_correct,by exact_mod_cast hw,hp⟩

end
end ThinMatmul.GroupedWidth
