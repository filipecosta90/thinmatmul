import ThinMatmul.PopulationWords

/-!
Finite factorial estimates for the number of reader words.
No asymptotic version of Stirling's formula is used. The two
bounds follow by applying the logarithm's tangent inequality
in opposite directions on each unit interval.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic Interpolate
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {a b c s : Nat} {x y : K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mul_sub (a b c : K) : a*(b-c) = a*b-a*c := by grind
def lf (L : Log K) (n : Nat) := L.ln (fact n:K)

theorem log_mono (L : Log K) (hx : 0 < x) (h : x ≤ y) : L.ln x ≤ L.ln y := by
  have hy : 0 < y := by grind
  have lo := L.upper _ (div_pos hx hy)
  rw [L.quotient _ _ hx hy] at lo
  have h' := div_le (a:=1) hy (show x ≤ 1*y by grind)
  grind

theorem log_nat_nonneg (L : Log K) (ha : 0 < a) : 0 ≤ L.ln (a:K) := by
  have h := cast_le (K:=K) (show 1 ≤ a from ha)
  rw [Semiring.natCast_one] at h
  have q := log_mono L (by grind) h
  rwa [L.one] at q

theorem lf_succ (L : Log K) (n : Nat) :
    lf L (n+1) = L.ln ((n:K)+1) + lf L n := by
  rw [lf,fact,Semiring.natCast_mul,log_mul L (cast_pos (by omega)) (cast_pos (fact_pos _)),
    Semiring.natCast_succ]
  rfl

theorem log_increments (L : Log K) (hx : 0 < x) :
    x*(L.ln (x+1)-L.ln x) ≤ 1 ∧ 1 ≤ (x+1)*(L.ln (x+1)-L.ln x) := by
  have hp : 0 < x+1 := by grind
  have lo := (log_sandwich L hp hx).1
  rw [L.quotient _ _ hp hx] at lo
  have hi := (log_sandwich L hx hp).1
  rw [L.quotient _ _ hx hp,show x*(L.ln x-L.ln (x+1)) =
      -(x*(L.ln (x+1)-L.ln x)) by grind] at hi
  grind

theorem lf_bounds (L : Log K) (n : Nat) :
    (n:K)*L.ln (n:K)-n ≤ lf L n ∧ lf L n ≤ ((n:K)+1)*L.ln ((n:K)+1)-n := by
  induction n with
  | zero =>
    have h : lf L 0 = 0 := by rw [lf,fact,Semiring.natCast_one,L.one]
    rw [h,Semiring.natCast_zero,show (0:K)+1 = 1 by grind,L.one]
    grind
  | succ n ih =>
    have hp : 0 < (n:K)+1 := by
      have h : (0:K) ≤ n := natCast_nonneg
      grind
    have lo : (n:K)*(L.ln ((n:K)+1)-L.ln (n:K)) ≤ 1 := by
      by_cases h : n = 0
      · rw [h,Semiring.natCast_zero,Semiring.zero_mul]
        grind
      · exact (log_increments L (cast_pos (by omega))).1
    have hi := (log_increments L hp).2
    rw [lf_succ, Semiring.natCast_succ]
    rw [mul_sub] at lo hi
    rw [Semiring.right_distrib _ 1 (L.ln ((n:K)+1)),
      Semiring.right_distrib _ 1 (L.ln ((n:K)+1+1))]
    grind

theorem mul_count (L : Log K) (w : Labels s) :
    L.ln ((typeWords w).length:K) +
      (lf L ((List.ofFn w).count 0) + lf L ((List.ofFn w).count 1) +
        lf L ((List.ofFn w).count 2) + lf L ((List.ofFn w).count 3)) = lf L s := by
  have hw := word_count w
  have hp := fact_pos s
  have h : 0 < (typeWords w).length := Nat.pos_of_ne_zero (fun he => by rw [he] at hw; simp at hw; omega)
  have e (i : Fin 4) := cast_pos (K:=K) (fact_pos ((List.ofFn w).count i))
  have p₁ := mul_pos (e 0) (e 1)
  have p₂ := mul_pos p₁ (e 2)
  have p₃ := mul_pos p₂ (e 3)
  unfold lf; rw [← hw,denominator,Semiring.natCast_mul,Semiring.natCast_mul,
    Semiring.natCast_mul,Semiring.natCast_mul,log_mul L (cast_pos h) p₃,
    log_mul L p₂ (e 3),log_mul L p₁ (e 2),log_mul L (e 0) (e 1)]

/-- A rounded count c contributes at most E*A+ln(s+1) loss
when c+1≤sπ+E and c≤A sπ. -/
theorem coordinate_loss (L : Log K) (hs : 0 < s) (hc : c ≤ s)
    {p A E : K} (hp : 0 < p) (he : 0 ≤ E)
    (hc' : (c:K)+1 ≤ (s:K)*p+E) (hcap : (c:K) ≤ A*((s:K)*p)) :
    lf L c ≤ (c:K)*L.ln (s:K) + c*L.ln p - c + A*E + L.ln ((s:K)+1) := by
  have hv : (0:K) ≤ c := natCast_nonneg
  have hz : 0 < (c:K)+1 := by grind
  have hx := mul_pos (cast_pos (K:=K) hs) hp
  have hd := L.upper _ (div_pos hz hx)
  have hn := log_mono L hz (show (c:K)+1 ≤ (s:K)+1 by have := cast_le (K:=K) hc; grind)
  have hE : 0 ≤ E/((s:K)*p) := by
    by_cases e : E = 0
    · rw [e]; grind
    · have := div_pos (show 0 < E by grind) hx
      grind
  have hi := div_le (a:=1+E/((s:K)*p)) hx (show (c:K)+1 ≤ (1+E/((s:K)*p))*((s:K)*p) by
    rw [Semiring.right_distrib,Field.div_mul_cancel (by grind),Semiring.one_mul]
    exact hc')
  rw [L.quotient _ _ hz hx, log_mul L (cast_pos hs) hp] at hd
  have he' := mul_le_mul_of_nonneg_left
    (show L.ln ((c:K)+1) - (L.ln (s:K) + L.ln p) ≤ E/((s:K)*p) by grind) hv
  have he'' := mul_le_mul_of_nonneg_right hcap hE
  rw [show A*((s:K)*p)*(E/((s:K)*p)) = A*E by grind] at he''
  have hlf := (lf_bounds L c).2
  rw [Semiring.right_distrib,Semiring.one_mul] at hlf
  rw [mul_sub,Semiring.left_distrib] at he'
  grind

end ThinMatmul.Population
