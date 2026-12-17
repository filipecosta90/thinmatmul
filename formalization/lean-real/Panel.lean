import ThinMatmul.SignedPanelWork
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Marked rows and narrow panels

Translate real cutoffs to the integral conditions for the counting
bounds and for the two realizations of one narrow panel plan.
-/

namespace ThinMatmul.Panel
universe u

noncomputable def width (s : ℕ) := ⌊(s:ℝ)^(1/262144:ℝ)⌋₊

theorem width_spec {s : ℕ} (hs : 0 < s) :
    0 < width s ∧ width s ^ 262144 ≤ s ∧ (s:ℝ)^(1/262144:ℝ) ≤ 2*width s := by
  have one : (1:ℝ) ≤ s := by exact_mod_cast hs
  have p : (1:ℝ) ≤ (s:ℝ)^(1/262144:ℝ) := by
    exact Real.one_le_rpow one (by norm_num)
  have q : 1 ≤ width s := Nat.le_floor (by simpa using p)
  refine ⟨q,?_,?_⟩
  · have t := pow_le_pow_left₀ (Nat.cast_nonneg (width s))
      (Nat.floor_le (zero_le_one.trans p)) 262144
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show (1/262144:ℝ)*(↑(262144:ℕ)) = 1 by norm_num,Real.rpow_one] at t
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow]
    exact t
  · have z : (1:ℝ) ≤ width s := by exact_mod_cast q
    have h : (s:ℝ)^(1/262144:ℝ) < width s + (1:ℝ) := Nat.lt_floor_add_one _
    linarith

private theorem products_le {s r a b : ℕ} (hs : 0 < s)
    (h : r * width s ≤ a*b*(width s + 15)) :
    (r:ℝ) ≤ (a:ℝ)*b*(1+30*(s:ℝ)^(-(1/262144:ℝ))) := by
  obtain ⟨hv,_,floor_bound⟩ := width_spec hs
  have pos : (0:ℝ) < width s := by exact_mod_cast hv
  have x : (0:ℝ) < (s:ℝ)^(1/262144:ℝ) := by positivity
  have size : (r:ℝ) * width s ≤ (a:ℝ)*b*(width s + (15:ℝ)) := by exact_mod_cast h
  rw [Real.rpow_neg (Nat.cast_nonneg _),← div_eq_mul_inv]
  refine le_trans (b := (a:ℝ)*b*(1+15/(width s:ℝ))) ?_ ?_
  · apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc _ (1+_),add_mul,div_mul_cancel₀ _ pos.ne',one_mul]
    exact size
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add_right ((div_le_div_iff₀ pos x).mpr (by linarith)) _

private theorem log_bound {s : ℕ} (hs : 0 < s) :
    (s.log2:ℝ)+1 ≤ Real.logb 2 (2*s) := by
  apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one,Real.rpow_natCast,mul_comm]
  exact_mod_cast Nat.mul_le_mul_left 2 (Nat.log2_self_le hs.ne')

set_option exponentiation.threshold 262144 in
/-- Lemma 2.2 with θ = 1/262144. Both versions compute exactly the
same products. The multiplication plan is independent of the field. -/
theorem narrow_panels {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let s := min a b
    ∃ P : Plan a b (width s),
      (P.products:ℝ) ≤ (a:ℝ)*b*(1+30*(s:ℝ)^(-(1/262144:ℝ))) ∧
      ∀ (K : Type u) [CommRing K], ∃ F : Fast K P,
        F.Valid ∧ F.Signed ∧ P.Correct K ∧
        F.work ≤ 100000000000*a*b ∧ F.eval = P.eval ∧
        (P.separateWork K:ℝ) ≤ 500 * Real.logb 2 (2*s) * a * b ∧
        P.separate = P.eval (K := K) := by
  have hs := lt_min ha hb
  obtain ⟨hv,fit,_⟩ := width_spec hs
  obtain ⟨P,count,run⟩ := signed_panel.{u} (v := width (min a b))
    (Nat.le_trans fit (min_le_left a b)) (Nat.le_trans fit (min_le_right a b)) hv
  refine ⟨P,products_le hs count,?_⟩
  intro K _
  obtain ⟨F,ok,sg,correct,shared,eval,cost,sep⟩ := run (K := K)
  refine ⟨F,ok,sg,correct,shared,eval,?_,sep⟩
  have c : (P.separateWork K:ℝ) ≤ 500 * ((min a b).log2 + (1:ℝ)) * a * b := by
    exact_mod_cast cost
  exact c.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_bound hs) (by norm_num)) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))

end ThinMatmul.Panel

namespace ThinMatmul.WeightedRows
variable {η : ℝ} {m r : ℕ}

/-- Raising the hypothesis on the marked fraction to the integer
cutoff t suffices whenever k η ≤ 2t. -/
theorem marked_gap (hη : 0 < η) (small : (r:ℝ) ≤ (4:ℝ)^(-2/η) * m)
    {k t : ℕ} (cutoff : k * η ≤ 2 * t) :
    r ≤ m ∧ 4^k*r^t ≤ m^t := by
  have four : (1:ℝ) ≤ 4 := by norm_num
  have pay : (4:ℝ)^(2/η) * r ≤ m := by
    rw [neg_div,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)] at small
    exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mp small
  constructor
  · have one : (1:ℝ) ≤ (4:ℝ)^(2/η) := Real.one_le_rpow four (by positivity)
    exact (Nat.cast_le (α := ℝ)).mp ((le_mul_of_one_le_left (Nat.cast_nonneg _) one).trans pay)
  · apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    apply le_trans _ (pow_le_pow_left₀ (by positivity) pay t)
    rw [mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4),← Real.rpow_natCast _ k]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le four
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hη).mpr cutoff

universe u
variable {I : Type u}

/-- The earlier marked-row lemma, counting requested words. The cutoff is the real
number ηd, including equality. -/
theorem requested_rows_real (L : List I) (mark : I → Bool)
    (ordinary : L.countP (fun x => !mark x) = m) (marked : L.countP mark = r)
    (hη : 0 < η) (small : (r:ℝ) ≤ (4:ℝ)^(-2/η) * m) (d : ℕ) :
    ((words L d).countP (fun w => decide (η*d ≤ (w.countP mark:ℝ))) : ℝ) ≤
      ((m:ℝ)/8)^d := by
  obtain ⟨few,gap⟩ := marked_gap hη small (k := 2*d) (t := ⌈η*d⌉₊)
    (by push_cast; nlinarith [Nat.le_ceil (η*d)])
  rw [pow_mul,show 4^2 = (16:ℕ) by decide] at gap
  have count := requested_rows L mark ordinary marked few gap
  simp only [Nat.ceil_le] at count
  rw [div_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast count

/-- Lemma A.1, counting all prefixes meeting the final cutoff. -/
theorem surviving_prefixes_real (L : List I) (mark : I → Bool)
    (ordinary : L.countP (fun x => !mark x) = m) (marked : L.countP mark = r)
    (hη : 0 < η) (small : (r:ℝ) ≤ (4:ℝ)^(-2/η) * m) (j : ℕ) :
    ((words L j).countP (fun w => decide (η*j/2 ≤ (w.countP mark:ℝ))) : ℝ) ≤
      ((m:ℝ)/2)^j := by
  obtain ⟨few,gap⟩ := marked_gap hη small (k := j) (t := ⌈η*j/2⌉₊)
    (by nlinarith [Nat.le_ceil (η*j/2)])
  have count := surviving_prefixes L mark ordinary marked few gap
  simp only [Nat.ceil_le] at count
  rw [div_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast count

end ThinMatmul.WeightedRows
