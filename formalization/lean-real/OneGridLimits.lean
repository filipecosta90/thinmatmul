import ShortGrouping

/-! The loss for cropping the rectangular grid to a square is a
constant, even when the rectangular tile is very far from square. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
namespace ThinMatmul.OneGrid
open ScanCircuit MultiTensor GroupedRect FiniteFormula
open Copies (combine major minor join_split sum_blocks)
open Real Filter ShortListScale
noncomputable section
universe w
variable {K : Type w} [Field K] {N a b k u v e : ℕ} {Q : Type}

def count (N a : ℕ) := (N+a-1)/a

theorem rounded (ha : 0 < a) (small : a ≤ N) :
    N ≤ count N a * a ∧ count N a * a ≤ 2*N := by
  unfold count
  rw [Nat.mul_comm]
  have e := Nat.div_add_mod (N+a-1) a
  have g := Nat.mod_lt (N+a-1) ha
  omega

theorem load (ha : 0 < a) (hb : 0 < b) (xa : a ≤ N) (xb : b ≤ N)
    {m : ℕ} (cap : m ≤ 4*(a*b)) :
    (((count N a * count N b:ℕ):ℝ)*m) ≤ 16*(N:ℝ)^2 := by
  have p : count N a * count N b * m ≤ 16*N^2 := by
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ cap
      _ = 4 * ((count N a * a) * (count N b * b)) := by ring
      _ ≤ 4 * (2*N*(2*N)) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (rounded ha xa).2 (rounded hb xb).2)
      _ = _ := by ring
  exact_mod_cast p

variable {L c η W : ℝ}

def saving (η c : ℝ) : ℝ := min (c/2) (η/2)

structure Allow (L η c : ℝ) (N : ℕ) : Prop where
  lo : 1 ≤ L
  pos : 0 < η
  small : η < 1/2
  cut : 0 < c
  scale : 64 ≤ L^saving η c
  size : L^(1/2-η/2) ≤ N

theorem Allow.terms (h : Allow L η c N) :
    16*(N:ℝ)^2*(L^(η/2)+3) ≤ (N:ℝ)^2*L^η := by
  have a := h.scale.trans (Real.rpow_le_rpow_of_exponent_le h.lo (min_le_right ..))
  have eq : L^η = (L^(η/2))^2 := by
    rw [← Real.rpow_mul_natCast (show 0 ≤ L by linarith [h.lo])]
    norm_num
  rw [eq,mul_comm 16,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

theorem Allow.extra (h : Allow L η c N) :
    1+16*(N:ℝ)^2 * L^(-c) ≤ (N:ℝ)^2 * L^(-saving η c) := by
  let z := saving η c
  have x : z ≤ η/2 := min_le_right ..
  have y : z ≤ c/2 := min_le_left ..
  have p : 0 < L := by linarith [h.lo]
  have lower : 64 ≤ L^z := h.scale
  have le := (Real.rpow_le_rpow_of_exponent_le h.lo
    (show z ≤ 1/2-η/2 by linarith [h.small])).trans h.size
  have eq : L^(-(2*z)) = (L^z)⁻¹ ^ 2 := by
    rw [Real.rpow_neg p.le,inv_pow,← Real.rpow_mul_natCast p.le]
    norm_num [mul_comm]
  have bound := Real.rpow_le_rpow_of_exponent_le h.lo (by linarith : -c ≤ -(2*z))
  rw [eq] at bound
  change _ ≤ (N:ℝ)^2*L^(-z)
  refine (add_le_add_right (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 16*(N:ℝ)^2)) _).trans ?_
  rw [Real.rpow_neg p.le]
  have lo := pow_le_pow_left₀ (show 0 ≤ L^z by positivity) le 2
  have t := mul_le_mul_of_nonneg_right lower (sq_nonneg (N:ℝ))
  field_simp
  nlinarith
end
end ThinMatmul.OneGrid
