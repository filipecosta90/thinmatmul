import ThinMatmul.GainsDivergence

/-!
The tilted probabilities extend Lemma E.2, as in companion S2.1. The divergence bound holds
throughout 0 < f < 1. The identities keep the full error terms of
the paper, so they can also be summed over a prefix of the schedule.
-/
namespace ThinMatmul.Gains
open Lean.Grind OrderedRing
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {p t f a b c x y : K}

def A (t f : K) := (1-f)*t/(1-f*t)
def B (t f : K) := f*t
def update (t i v : K) := (1-t)*v+t*i

theorem tilted (ht : 0 < t) (ht' : 2*t ≤ 1) (hf : 0 < f) (hf' : f < 1) :
    0 < A t f ∧ A t f < 1 ∧ 0 < B t f ∧ B t f < 1 := by
  have h := mul_lt_mul_of_pos_right hf' ht
  have h' := mul_pos hf ht
  have hd : 0 < 1-f*t := by grind
  have e : (1-f)*t < 1-f*t := by rw [show (1-f)*t = t-f*t by grind]; grind
  exact ⟨div_pos (mul_pos (by grind) ht) hd,div_lt_one e hd,h',by unfold B; grind⟩

theorem tilt_diff (ht : 0 < t) (ht' : 2*t ≤ 1) (_hf : 0 < f) (hf' : f < 1) :
    A t f-A₀ t = (1-2*f)*A₀ t*(1-A t f) ∧ B t f-B₀ t = (2*f-1)*B₀ t := by
  have h := mul_lt_mul_of_pos_right hf' ht
  unfold A A₀ B B₀
  grind

theorem cancel_le (hx : 0 < x) (h : a*x ≤ b*x) : a ≤ b := by
  by_cases e : b < a
  · have := mul_lt_mul_of_pos_right e hx
    grind
  · grind

theorem div_le (hy : 0 < y) (h : x ≤ a*y) : x/y ≤ a := by
  apply cancel_le hy
  rw [Field.div_mul_cancel (by grind)]
  exact h

theorem base_le (ht : 0 < t) (ht' : 2*t ≤ 1) : A₀ t ≤ t ∧ B₀ t ≤ t := by
  unfold A₀ B₀
  constructor
  · have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2-t by grind) (show 0 ≤ t by grind)
    exact div_le (by grind) (by grind)
  · grind

theorem small_divergence (L : Log K) (hp : 2 ≤ p) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b ≤ t) (ht' : 2*t ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h : (a-b)^2 = (2*f-1)^2*b*(b*c*c)) :
    0 ≤ divergence L p a b ∧ divergence L p a b ≤ 8*(f-1/2)^2*t := by
  have b1 : b < 1 := by grind
  obtain ⟨lo,hi⟩ := divergence_bounds L hp ha ha' hb b1
  refine ⟨lo, Std.le_trans hi (div_le (mul_pos hb (by grind)) ?_)⟩
  have bc : b*c ≤ b := by
    have := mul_le_mul_of_nonneg_left hc' (show 0 ≤ b by grind)
    grind
  have bc' : b*c*c ≤ b*c := by
    have := mul_le_mul_of_nonneg_left hc' (mul_nonneg (show 0 ≤ b by grind) hc)
    grind
  have ht : t ≤ t*(2*(1-b)) := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 2*(1-b) by grind) (show 0 ≤ t by grind)
    grind
  have z := mul_le_mul_of_nonneg_left (show b*c*c ≤ t*(2*(1-b)) by grind)
    (mul_nonneg (sq_nonneg (a:=2*f-1)) (show 0 ≤ b by grind))
  rw [h, show 8*(f-1/2)^2*t*(b*(1-b)) = (2*f-1)^2*b*(t*(2*(1-b))) by grind]
  exact z

/-- Explicit per-split constants in E.2. Substituting f=1/2+M/n
gives the paper's O(M² t/n²) bound. -/
theorem divergence_loss (L : Log K) (ht : 0 < t) (ht' : 2*t ≤ 1)
    (hf : 0 < f) (hf' : f < 1) :
    (0 ≤ divergence L (p₁ t) (A t f) (A₀ t) ∧
      divergence L (p₁ t) (A t f) (A₀ t) ≤ 8*(f-1/2)^2*t) ∧
    (0 ≤ divergence L (p₂ t) (B t f) (B₀ t) ∧
      divergence L (p₂ t) (B t f) (B₀ t) ≤ 8*(f-1/2)^2*t) := by
  obtain ⟨p,q⟩ := parents ht ht'
  obtain ⟨a,a',b,b'⟩ := tilted ht ht' hf hf'
  obtain ⟨a₀,_,b₀,_⟩ := probabilities ht ht'
  obtain ⟨h₁,h₂⟩ := base_le ht ht'
  obtain ⟨e₁,e₂⟩ := tilt_diff ht ht' hf hf'
  constructor
  · apply small_divergence (c:=1-A t f) L p a a' a₀ h₁ ht' (by grind) (by grind)
    rw [e₁]
    grind
  · apply small_divergence (c:=1) L q b b' b₀ h₂ ht' (by grind) (by grind)
    rw [e₂]
    grind

/-- A pair of exchange moves is one scalar update on each coordinate.
Here j is the indicator of X and i that of the chosen second leg. -/
theorem pair_update (ht : 0 < t) (ht' : 2*t ≤ 1) (_hf : 0 < f) (hf' : f < 1)
    (i j v : K) :
    (1-A t f)*(1-B t f) = 1-t ∧
    update (B t f) i (update (A t f) j v) = update t ((1-f)*j+f*i) v ∧
    update (B t f) i (update (A t f) 0 (f*v)) = f*update t i v ∧
    update (B t f) 0 (update (A t f) 1 (1-f)) = 1-f := by
  have h := mul_lt_mul_of_pos_right hf' ht
  have e : 0 < 1-f*t := by grind
  have d : A t f*(1-f*t) = (1-f)*t := Field.div_mul_cancel (by grind)
  unfold B update
  grind

/-- Exact pair gains, isolating the two divergence errors and the
single scalar error (1-A)S-t in the midpoint approximation. -/
theorem pair_gains (L : Log K) (ht : 0 < t) (ht' : 2*t ≤ 1)
    (hf : 0 < f) (hf' : f < 1) (i v cross : K) :
    let a := A t f
    let b := B t f
    let e₁ := gain L (p₁ t) a
    let e₂ := gain L (p₂ t) b
    let d₁ := divergence L (p₁ t) a (A₀ t)
    let d₂ := divergence L (p₂ t) b (B₀ t)
    let err := (1-a)*step L t-t
    f*v*e₁+i*(1-f*(1-a))*e₂ =
      i*step L t-f*(update t i v-v) + f*(v-i)*err - f*v*d₁ - i*(1-f*(1-a))*d₂ ∧
    f*(1-a)*cross*e₂ = f*t*cross + f*cross*err - f*(1-a)*cross*d₂ := by
  obtain ⟨a,a',b,b'⟩ := tilted ht ht' hf hf'
  obtain ⟨e₁,e₂⟩ := gain_identities L ht ht' a a' b b'
  simp only [e₁,e₂,update]
  grind

end ThinMatmul.Gains
