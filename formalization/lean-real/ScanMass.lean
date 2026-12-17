import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! Counting the selected rows in Lemma A.1. Each factor may have its own row set. -/
namespace ThinMatmul.SharedScan
noncomputable section
open scoped BigOperators
open Classical

theorem mass_count {D : Type} [Fintype D] {I : D → Type} [∀ i, Fintype (I i)]
    (s : ∀ i, I i → ℝ) (a t : ℝ) (h : ∀ i, (∑ r, Real.exp (s i r)) ≤ a) :
    (Fintype.card {r : (∀ i, I i) // t ≤ ∑ i, s i (r i)} : ℝ) ≤
      a ^ Fintype.card D * Real.exp (-t) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), Fintype.card_subtype]
  let rows := Finset.univ.filter (fun r : ∀ i, I i => t ≤ ∑ i, s i (r i))
  calc
    (rows.card : ℝ) * Real.exp t = ∑ _ ∈ rows, Real.exp t := by simp
    _ ≤ ∑ r ∈ rows, Real.exp (∑ i, s i (r i)) :=
      Finset.sum_le_sum fun _ hr => Real.exp_le_exp.mpr (Finset.mem_filter.mp hr).2
    _ ≤ ∑ r : ∀ i, I i, Real.exp (∑ i, s i (r i)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => (Real.exp_pos _).le)
    _ = ∏ i, ∑ r, Real.exp (s i r) := by
      rw [Fintype.prod_sum (fun i r => Real.exp (s i r))]
      simp only [Real.exp_sum]
    _ ≤ ∏ _ : D, a := Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (fun i _ => h i)
    _ = a ^ Fintype.card D := by simp

theorem full_count {d m : ℕ} {I : Fin d → Type} [∀ i, Fintype (I i)]
    (s : ∀ i, I i → ℝ) (ρ γ : ℝ) (h : ∀ i, (∑ r, Real.exp (s i r)) ≤ ρ * m) :
    (Fintype.card {r : (∀ i, I i) // (d:ℝ) * γ ≤ ∑ i, s i (r i)} : ℝ) ≤
      (ρ * m * Real.exp (-γ)) ^ d := by
  rw [mul_pow, ← Real.exp_nat_mul, mul_neg]
  have bound := mass_count s (ρ * m) (d * γ) h
  rw [Fintype.card_fin] at bound
  refine le_trans (le_of_eq ?_) bound
  congr 2
  exact Subsingleton.elim _ _

end
end ThinMatmul.SharedScan

/-! The geometric sum pays for the degree at each depth of a polynomial scan.
The last summand pays for decoding every coefficient of each selected row. -/
namespace ThinMatmul.SharedScan
noncomputable section
open scoped BigOperators

theorem weighted_geo {ρ : ℝ} (hp : 0 < ρ) (hs : ρ < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j:ℝ)+1) * ρ^j) ≤ 1/(1-ρ)^2 := by
  have tail : (∑ j ∈ Finset.range n, ((j:ℝ)+1) * ρ^j) * (1-ρ)^2 +
      ρ^n * (1 + (n:ℝ)*(1-ρ)) = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, pow_succ ρ]
      exact (by ring : _ = (∑ j ∈ Finset.range n, ((j:ℝ)+1) * ρ^j) * (1-ρ)^2 +
        ρ^n * (1 + (n:ℝ)*(1-ρ))).trans ih
  have h : 0 < 1-ρ := sub_pos.mpr hs
  exact (le_div_iff₀ (pow_pos h 2)).mpr
    (le_trans (le_add_of_nonneg_right (by positivity)) tail.le)

theorem final_term {ρ : ℝ} (hp : 0 < ρ) (hs : ρ < 1) (n : ℕ) :
    ((n:ℝ)+1) * ρ^n ≤ 1/(1-ρ)^2 := by
  refine le_trans ?_ (weighted_geo hp hs (n+1))
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)

theorem aggregate {ρ χ V L w B q d D encode scan decode : ℝ}
    (hp : 0 < ρ) (hs : ρ < 1) (hc : 0 < χ) (hc1 : χ ≤ 1)
    (hv : 0 ≤ V) (hl : 1 ≤ L) (hw : 0 ≤ w) (hb : 0 ≤ B) (hq : 0 ≤ q)
    (hd : 0 ≤ d) (hdw : d ≤ 8*w) (cover : q*w ≤ 2*B) (hD : D ≤ 2305/χ)
    (en : encode ≤ 96*w*V) (sc : scan ≤ d*D*(V*L/(1-ρ)^2))
    (de : decode ≤ 96*w*(V*L/(1-ρ)^2)) :
    q*(encode + scan + decode) ≤ 40000*B*V*L/((1-ρ)^2*χ) := by
  let T := V*L/(1-ρ)^2
  let U := T/χ
  have p := sub_pos.mpr hs
  have limit : (1-ρ)^2 ≤ 1 := pow_le_one₀ p.le (sub_le_self _ hp.le)
  have v : V ≤ T := (le_mul_of_one_le_right hv hl).trans
    (le_div_self (by positivity) (pow_pos p 2) limit)
  have u : T ≤ U := le_div_self (hv.trans v) hc hc1
  have e := en.trans (mul_le_mul_of_nonneg_left (v.trans u) (by positivity))
  have f := de.trans (mul_le_mul_of_nonneg_left u (by positivity))
  have g : scan ≤ 18440*w*U := calc
    _ ≤ d*D*T := sc
    _ ≤ (8*w)*(2305/χ)*T := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hD hd).trans
        (mul_le_mul_of_nonneg_right hdw (by positivity))) (hv.trans v)
    _ = 18440*w*U := by unfold U; ring
  have price : encode + scan + decode ≤ 18632*w*U := by linarith only [e,f,g]
  have pu := hv.trans (v.trans u)
  calc
    _ ≤ q*(18632*w*U) := mul_le_mul_of_nonneg_left price hq
    _ = 18632*(q*w)*U := by ring
    _ ≤ 18632*(2*B)*U := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left cover (by norm_num)) pu
    _ ≤ 40000*B*U := mul_le_mul_of_nonneg_right (by linarith only [hb]) pu
    _ = _ := by unfold U T; simp only [div_eq_mul_inv, mul_inv_rev]; ring

end
end ThinMatmul.SharedScan
