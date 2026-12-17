import TiltClock

/-! The same integer engine supplies the root. Neither the program
nor the price of obtaining its wire data is an input to the run. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L m d r t a b K : ℕ}

open WordRAM Straight PackedRam
variable {k : ℕ} {g : Engine t L} {fee : ℕ → ℕ → ℕ → ℕ} {Δ : ℝ}

def Affordable (fee : ℕ → ℕ → ℕ → ℕ) (k : ℕ) :=
  ∀ a b K, 0 < a → 0 < b → 0 < K → fee a b K ≤ (a*b+K+2)^k

def Engine.face (g : Engine t L) (a b K : ℕ) : Straight.Output a K b :=
  let p := g.build a b K
  letI := p.eq
  ⟨p.P.reorient,p.eq,(p.P.reorient_spec p.ok).1⟩

theorem Engine.face_le (g : Engine t L) (a b K : ℕ) (hb : 0 < b) :
    (g.face a b K).P.work ≤ 3*(g.build a b K).P.work := by
  let p := g.build a b K
  let _ := p.eq
  have rank : a*K ≤ p.P.work := (output_rank p.ok hb).trans (by unfold Bilinear.work;omega)
  exact (p.P.reorient_spec p.ok).2.2.trans (by change a*K+2*p.P.work ≤ 3*p.P.work;omega)

def Clocked (g : Engine t L) (fee : ℕ → ℕ → ℕ → ℕ) (k : ℕ) (ρ x Δ w : ℝ) :=
  let y := x/(↑(k+3 : ℕ) : ℝ)
  let i := rows ρ y
  let j := cols ρ y
  let z := side (κ ρ+Δ) y
  let Q := (g.face i j z).P
  Q.Correct ∧ (Q.work:ℝ) ≤ 3*(2:ℝ)^(w*y) ∧
    ∀ {U : Type} [AddCommGroup U] {l : List (Digit U)} {h C : ℕ}, 0 < h →
    2^(16*h) ≤ rows ρ x * cols ρ x →
    0 < lengthBits 0 l → lengthBits 0 l ≤ C*h → Valid l →
    WordRAM.BoundaryMeter C h (rows ρ x) (side (κ ρ+Δ) x) (cols ρ x) k l Q (fee i j z)
      (wideRate C (k+3) (rootPrice k) * ((3:ℝ)^(k+3)*(2:ℝ)^(w*x)))

theorem clocked (paid : Affordable fee k) (root : Achieved g ρ (x/(↑(k+3 : ℕ) : ℝ)) Δ w)
    (le : 2+w ≤ y) (pos : 0 ≤ x) : Clocked g fee k ρ x Δ y := by
  let s := k+3
  let r := x/(s:ℝ)
  have hs : 0 < s := by unfold s;omega
  have hr : 0 ≤ r := div_nonneg pos (by positivity)
  let Q := g.face (rows ρ r) (cols ρ r) (side (κ ρ+Δ) r)
  have size : (Q.P.work:ℝ) ≤ 3*(2:ℝ)^(y*r) := by
    have h := g.face_le (rows ρ r) (cols ρ r) (side (κ ρ+Δ) r) (Aspect.side_pos _)
    refine (show (Q.P.work:ℝ) ≤ 3*((g.build (rows ρ r) (cols ρ r) (side (κ ρ+Δ) r)).P.work:ℝ) by exact_mod_cast h).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
    exact root.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right le hr))
  refine ⟨Q.ok,size,?_⟩
  intro U inst l h C hh budget hs' fit ok
  have small (p : ℝ) : 0 < side p r := Aspect.side_pos _
  refine WideRun.meter ?_ Q.ok (small _) (small _) (small _)
    (paid _ _ _ (small _) (small _) (small _))
  refine wide_run hh budget (Aspect.side_pos _) hs' fit ok (small _) (small _) (small _)
    (scale_le hs _ x) (scale_le hs _ x) (scale_le hs _ x) Q.P Q.ok ?_ _
  apply (pow_le_pow_left₀ (by positivity) size s).trans
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact le_of_eq (by unfold r;congr 2;field_simp)

end ThinMatmul.Cascade.Compile.Guarded.First
