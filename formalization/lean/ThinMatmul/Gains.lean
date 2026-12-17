import Std

/-!
The ratio table in Lemma B.2. This calculation is independent of any
analytic implementation of logarithms. The field may for example be
Rat. A logarithm, when used, is a parameter with explicit hypotheses.
-/
namespace ThinMatmul.Gains
open Lean.Grind OrderedRing
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- Only positive arguments occur in the gain and divergence formulas. -/
structure Log (K : Type v) [Field K] [LE K] [LT K] where
  ln : K → K
  quotient : ∀ x y, 0 < x → 0 < y → ln (x/y) = ln x - ln y
  upper : ∀ x, 0 < x → ln x ≤ x-1

def p₁ (t : K) := 2/t-1
def p₂ (t : K) := 2/t-2
def A₀ (t : K) := t/(2-t)
def B₀ (t : K) := t/2

/-- Probability of an ordinary label of multiplicity m, given
exchange probability a and parent multiplicity p. -/
def ordinary (p a m : K) := m*(1-a)/(p+1)

def ratio (p m w : K) := m/(p*w)

def step (L : Log K) (t : K) := -L.ln (1-t)

variable {p t a m x y : K}

theorem div_pos (hx : 0 < x) (hy : 0 < y) : 0 < x/y := by
  have h := Field.div_mul_cancel (x:=x) (y:=y) (by grind)
  by_cases e : x/y ≤ 0
  · have := mul_le_mul_of_nonneg_right e (show 0 ≤ y by grind)
    grind
  · grind

theorem div_lt_one (hx : x < y) (hy : 0 < y) : x/y < 1 := by
  have h := Field.div_mul_cancel (x:=x) (y:=y) (by grind)
  by_cases e : 1 ≤ x/y
  · have := mul_le_mul_of_nonneg_right e (show 0 ≤ y by grind)
    grind
  · grind

theorem parents (ht : 0 < t) (ht' : 2*t ≤ 1) : 2 ≤ p₁ t ∧ 2 ≤ p₂ t := by
  have hd : 4 ≤ 2/t := by
    by_cases h : 2/t < 4
    · have := mul_lt_mul_of_pos_right h ht
      have := Field.div_mul_cancel (x:=(2:K)) (y:=t) (by grind)
      grind
    · grind
  unfold p₁ p₂
  grind

theorem probabilities (ht : 0 < t) (ht' : 2*t ≤ 1) :
    0 < A₀ t ∧ A₀ t < 1 ∧ 0 < B₀ t ∧ B₀ t < 1 := by
  unfold A₀ B₀
  exact ⟨div_pos ht (by grind), div_lt_one (by grind) (by grind),
    div_pos ht (by grind), div_lt_one (by grind) (by grind)⟩

theorem ordinary_pos (hp : 2 ≤ p) (ha : a < 1) (hm : 0 < m) : 0 < ordinary p a m :=
  div_pos (mul_pos hm (by grind)) (by grind)

/-- The three ordinary probabilities add up to 1-a. -/
theorem ordinary_sum (hp : 2 ≤ p) (a : K) :
    ordinary p a (p-1) + ordinary p a 1 + ordinary p a 1 = 1-a := by
  unfold ordinary
  grind

/-- Parent fractions on X, including the two possible exchange lengths. -/
theorem fractions (ht : 0 < t) (ht' : 2*t ≤ 1) :
    A₀ t = 1/p₁ t ∧ B₀ t = (1-t)/p₂ t ∧
    ∀ m, ordinary (p₁ t) (A₀ t) m = m*(1-t)/p₁ t ∧
         ordinary (p₂ t) (B₀ t) m = m*(1-t)/p₂ t := by
  obtain ⟨h₁,h₂⟩ := parents ht ht'
  unfold p₁ p₂ at *
  unfold A₀ B₀ ordinary
  grind

theorem ratio_fraction (hp : 2 ≤ p) (hm : 0 < m) (hd : 0 < x) :
    ratio p m (m*x/p) = 1/x := by
  have hmp := mul_pos hm hd
  have h : 0 < p*(m*x/p) :=
    mul_pos (by grind) (div_pos hmp (by grind))
  unfold ratio
  grind

/-- Lemma B.2, both rows of the gain table for every positive
ordinary multiplicity, in particular p-1, 1, 1. -/
theorem ratio_table (ht : 0 < t) (ht' : 2*t ≤ 1) :
    (∀ m, 0 < m →
      ratio (p₁ t) m (ordinary (p₁ t) (A₀ t) m) = 1/(1-t) ∧
      ratio (p₂ t) m (ordinary (p₂ t) (B₀ t) m) = 1/(1-t)) ∧
    ratio (p₁ t) 1 (A₀ t) = 1 ∧ ratio (p₂ t) 1 (B₀ t) = 1/(1-t) := by
  obtain ⟨h₁,h₂⟩ := parents ht ht'
  obtain ⟨a₁,a₂,h⟩ := fractions ht ht'
  have hd : 0 < 1-t := by grind
  refine ⟨?_,?_,?_⟩
  · intro m hm
    rw [(h m).1, (h m).2]
    exact ⟨ratio_fraction h₁ hm hd, ratio_fraction h₂ hm hd⟩
  · have e := ratio_fraction h₁ (m:=1) (x:=1) (by grind) (by grind)
    rw [a₁]
    grind
  · have e := ratio_fraction h₂ (m:=1) (by grind) hd
    rw [a₂]
    grind

theorem Log.one (L : Log K) : L.ln 1 = 0 := by
  have h := L.quotient 1 1 (by grind) (by grind)
  grind

theorem Log.reciprocal (L : Log K) (hx : 0 < x) : L.ln (1/x) = -L.ln x := by
  rw [L.quotient 1 x (by grind) hx, L.one]
  grind

theorem step_nonneg (L : Log K) (ht : 0 < t) (ht' : 2*t ≤ 1) : 0 ≤ step L t := by
  have := L.upper (1-t) (by grind)
  unfold step
  grind

end ThinMatmul.Gains
