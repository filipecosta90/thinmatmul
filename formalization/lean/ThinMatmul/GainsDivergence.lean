import ThinMatmul.Gains

/-!
Four-label gains for the binary split and batch packing. The ordinary weights always
have the same proportions. The four-term divergence therefore
reduces exactly to a binary divergence.
-/
namespace ThinMatmul.Gains
open Lean.Grind OrderedRing
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {p m a b t x y : K}

def mean (p a : K) (f : K → K) (e : K) :=
  ordinary p a (p-1)*f (p-1) + ordinary p a 1*f 1 + ordinary p a 1*f 1 + a*e

def gain (L : Log K) (p a : K) := mean p a
  (fun m => L.ln (ratio p m (ordinary p a m))) (L.ln (ratio p 1 a))

def divergence (L : Log K) (p a b : K) := mean p a
  (fun m => L.ln (ordinary p a m / ordinary p b m)) (L.ln (a/b))

theorem mean_const (hp : 2 ≤ p) (a c : K) (f : K → K) (e : K)
    (hc : ∀ m, 0 < m → f m = c) : mean p a f e = (1-a)*c+a*e := by
  rw [mean, hc (p-1) (by grind), hc 1 (by grind)]
  have := ordinary_sum hp a
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mean_add (p a : K) (f g : K → K) (u v : K) :
    mean p a f u + mean p a g v = mean p a (fun m => f m + g m) (u+v) := by
  unfold mean
  grind

theorem mean_base (L : Log K) (ht : 0 < t) (ht' : 2*t ≤ 1) (a : K) :
    mean (p₁ t) a (fun m => L.ln (ratio (p₁ t) m (ordinary (p₁ t) (A₀ t) m)))
      (L.ln (ratio (p₁ t) 1 (A₀ t))) = (1-a)*step L t ∧
    mean (p₂ t) a (fun m => L.ln (ratio (p₂ t) m (ordinary (p₂ t) (B₀ t) m)))
      (L.ln (ratio (p₂ t) 1 (B₀ t))) = step L t := by
  obtain ⟨h₁,h₂⟩ := parents ht ht'
  obtain ⟨tab,e₁,e₂⟩ := ratio_table ht ht'
  have s : L.ln (1/(1-t)) = step L t := L.reciprocal (by grind)
  constructor
  · rw [mean_const h₁ a (step L t), e₁, L.one]
    · grind
    · intro m hm
      rw [(tab m hm).1, s]
  · rw [mean_const h₂ a (step L t), e₂, s]
    · grind
    · intro m hm
      rw [(tab m hm).2, s]

/-- Both gains in Lemma B.2, including their signs. -/
theorem ordinary_gains (L : Log K) (ht : 0 < t) (ht' : 2*t ≤ 1) :
    gain L (p₁ t) (A₀ t) = (1-A₀ t)*step L t ∧ gain L (p₂ t) (B₀ t) = step L t ∧
    0 ≤ gain L (p₁ t) (A₀ t) ∧ 0 ≤ gain L (p₂ t) (B₀ t) := by
  have h₁ : gain L (p₁ t) (A₀ t) = (1-A₀ t)*step L t := (mean_base L ht ht' (A₀ t)).1
  have h₂ : gain L (p₂ t) (B₀ t) = step L t := (mean_base L ht ht' (B₀ t)).2
  have h := step_nonneg L ht ht'
  have := (probabilities ht ht').2.1
  rw [h₁,h₂]
  exact ⟨rfl,rfl,mul_nonneg (by grind) h,h⟩

theorem log_change (L : Log K) (hp : 2 ≤ p) (hm : 0 < m) (hx : 0 < x) (hy : 0 < y) :
    L.ln (ratio p m x) + L.ln (x/y) = L.ln (ratio p m y) := by
  have hp' : 0 < p := by grind
  have h₁ := mul_pos hp' hx
  have h₂ := mul_pos hp' hy
  have e : ratio p m x = ratio p m y / (x/y) := by
    have := div_pos hx hy
    unfold ratio
    grind
  rw [e, L.quotient (ratio p m y) _ (div_pos hm h₂) (div_pos hx hy)]
  grind

theorem change_of_measure (L : Log K) (hp : 2 ≤ p) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) :
    gain L p a + divergence L p a b =
      mean p a (fun m => L.ln (ratio p m (ordinary p b m))) (L.ln (ratio p 1 b)) := by
  have h (m : K) (hm : 0 < m) := log_change L hp hm
    (ordinary_pos hp ha' hm) (ordinary_pos hp hb' hm)
  rw [gain, divergence, mean_add]
  simp only [mean, h (p-1) (by grind), h 1 (by grind), log_change L hp (m:=1) (by grind) ha hb]

/-- Changing the exchange probability incurs exactly the divergence
penalty, on both moves. No small-perturbation assumption is needed. -/
theorem gain_identities (L : Log K) (ht : 0 < t) (ht' : 2*t ≤ 1)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    gain L (p₁ t) a = (1-a)*step L t - divergence L (p₁ t) a (A₀ t) ∧
    gain L (p₂ t) b = step L t - divergence L (p₂ t) b (B₀ t) := by
  obtain ⟨h₁,h₂⟩ := parents ht ht'
  obtain ⟨a₁,a₂,b₁,b₂⟩ := probabilities ht ht'
  have x := (change_of_measure L h₁ ha ha' a₁ a₂).trans (mean_base L ht ht' a).1
  have y := (change_of_measure L h₂ hb hb' b₁ b₂).trans (mean_base L ht ht' b).2
  grind

theorem binary_divergence (L : Log K) (hp : 2 ≤ p) (hb : b < 1) (a : K) :
    divergence L p a b = (1-a)*L.ln ((1-a)/(1-b))+a*L.ln (a/b) := by
  apply mean_const hp
  intro m hm
  have h := ordinary_pos hp hb hm
  apply congrArg L.ln
  unfold ordinary at *
  grind

theorem log_sandwich (L : Log K) (hx : 0 < x) (hy : 0 < y) :
    x-y ≤ x*L.ln (x/y) ∧ x*L.ln (x/y) ≤ x*(x/y-1) := by
  have h := mul_le_mul_of_nonneg_left (L.upper (y/x) (div_pos hy hx)) (show 0 ≤ x by grind)
  have h' := mul_le_mul_of_nonneg_left (L.upper (x/y) (div_pos hx hy)) (show 0 ≤ x by grind)
  rw [L.quotient _ _ hy hx] at h
  refine ⟨?_,h'⟩
  rw [L.quotient _ _ hx hy]
  have e : x*(y/x - 1) = y-x := by grind
  have f : x*(L.ln x-L.ln y) = -(x*(L.ln y-L.ln x)) := by grind
  grind

/-- A finite relative entropy bound for the actual four-label law. -/
theorem divergence_bounds (L : Log K) (hp : 2 ≤ p) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) :
    0 ≤ divergence L p a b ∧ divergence L p a b ≤ (a-b)^2/(b*(1-b)) := by
  have h := log_sandwich L ha hb
  have h' := log_sandwich (x:=1-a) (y:=1-b) L (by grind) (by grind)
  have pos := mul_pos hb (show 0 < 1-b by grind)
  have e : (1-a)*((1-a)/(1-b)-1) + a*(a/b-1) = (a-b)^2/(b*(1-b)) := by grind
  rw [binary_divergence L hp hb', ← e]
  grind

end ThinMatmul.Gains
