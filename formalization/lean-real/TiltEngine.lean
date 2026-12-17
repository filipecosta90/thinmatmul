import TiltReach
import TiltEmit

/-! One integer generator works on the whole compact interval.
It searches over the scales, with no access to the real logarithms
or the asymptotic inequalities used in the existence argument. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L m d r t a b K : ℕ}

open IntegerScale (child child_eq)

theorem room_for_scale (hn : 513 ≤ n) (big : 3*(n:ℝ)*Φ n ≤ x) :
    n ≤ (rows ρ x * cols ρ x).log2 := by
  have ph : 1 ≤ (Φ n:ℝ) := by exact_mod_cast (phi_bounds hn).1
  have nx : (n:ℝ) ≤ 2*x := by
    linarith [mul_le_mul_of_nonneg_left ph (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) n]
  have ar : (2:ℝ)^n ≤ (rows ρ x:ℝ)*cols ρ x := by
    rw [← Real.rpow_natCast]
    exact (rpow_le_rpow_of_exponent_le (by norm_num) nx).trans (vol_le ρ x)
  have le : 2^n ≤ rows ρ x * cols ρ x := by exact_mod_cast ar
  have pos := (Nat.two_pow_pos n).trans_le le
  exact le_of_not_gt (by rw [Nat.log2_lt pos.ne']; exact not_lt_of_ge le)

def Engine.Ready (g : Engine t L) (C D : ℝ) :=
  ∀ n ≥ g.start, ∀ ρ x : ℝ, 1/(t:ℝ) ≤ ρ → ρ ≤ 1-1/(t:ℝ) → 3*(n:ℝ)*Φ n ≤ x →
    let q := SharpBoundary.quotient L D n x
    Φ n ≤ q ∧ (q:ℝ) ≤ x/n ∧
    ∀ M : ℕ, M^2 ≤ n → ∀ K : ℕ, (K:ℝ) ≤ (2:ℝ)^(κ ρ*x + 2*κ ρ*M*q - (1+3*C)*q) →
      ((g.build (rows ρ x) (cols ρ x) K).P.work:ℝ) ≤
        vol x*wideFactor n q M (slack L+42)

theorem engines (ht : 2 ≤ t) (hl : 184921 ≤ L) :
    ∃ (g : Engine t L) (C D : ℝ), 1 ≤ C ∧ 0 ≤ D ∧ slack L+42 ≤ C ∧ g.Ready C D := by
  have hd : (0:ℝ) < 1/t := by positivity
  obtain ⟨C,D,cp,dp,ac,ample,ok⟩ := outer_levels hd hl (slack_one L)
  obtain ⟨N,all⟩ := eventually_atTop.mp ((stations ht hl).and (ok.and
    ((grows.eventually ok).and (grows.eventually (grows.eventually ok)))))
  let g : Engine t L := ⟨N,fun n hn => (all n hn).1⟩
  refine ⟨g,C,D,cp,dp,ac,?_⟩
  intro n hn ρ x lo hi big
  obtain ⟨_,first,mid,last⟩ := all n hn
  have ready : Goal (g.ready n hn) C D ρ x := by
    let F (u v : ℕ) := ∀ e : Stations n u v t L, Goal e C D ρ x
    suffices h : F (child n) (child (child n)) from h _
    have a : 0 < n := Nat.lt_of_lt_of_le (by decide) first.1.1
    have b : 0 < s n := Nat.lt_of_lt_of_le (by decide) mid.1.1
    rw [child_eq a,child_eq b]
    exact fun e => reaches e ht lo hi ac cp ample first.1 mid.2 last.2 big
  refine ⟨ready.1,ready.2.1,?_⟩
  intro M hm K width
  exact g.use (g.hit hn (room_for_scale first.1.1 big) (ready.2.2 M hm K width))

end ThinMatmul.Cascade.Compile.Guarded.First
