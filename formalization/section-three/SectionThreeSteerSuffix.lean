import SectionThreeSteerStep
import GrowForestInitial

/-! Pass the actual grid shift of the first root to the remaining
halvings. One extra round pays for an odd initial interval count. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ThinMatmul.Border.Grow.Steer
open Real Paired
open Fine (lg pow mono grid)
open Rate (ell)
open Tail.Toss.Root (factor slope Pass occupation)
variable {δ R A Z D x ρ : ℝ} {d n w m t : ℕ} {V W : Box} {a : Tail.Jobs} {b : List Bool}

theorem suffix (cfg : Config δ R A Z D x ρ d) (eq : w=⌊2*x-2*d⌋₊)
    (half : n=w/2) (dn : d≤n)
    (seed : State δ R A Z x ρ d 0 w 0 V 0 0)
    (many : pow ((n:ℝ)-151*R*(ell x:ℝ)^3) ≤ m)
    (times : a.map Prod.fst = Dyadic.times ℝ (Tail.Toss.wide n))
    (ok : ∀ z ∈ a, 0<z.1 ∧ 2*z.1≤1) (len : b.length = (Tail.moves a).length)
    (pass : Pass n (Flex.choose δ x ρ 0 w V) (slope δ) (factor δ) (ell x) a b)
    (ht : (t:ℝ) ≤ R*ell x*ell x)
    (dr : (t:ℝ)*(14*Grid.loss (grid (ell x))) ≤ 1/2)
    (close : Close (grid (ell x)) t V W (scores a b)) :
    Line δ R A Z x ρ d n (w-n) (ell x+1) m W (occupation a b) (shift (ell x) t) := by
  have dp := cfg.dp
  have ep := cfg.hl
  have rp := cfg.rp
  have bp := cfg.sc.bp
  have l : 1 ≤ (ell x:ℝ) := by exact_mod_cast (show 1 ≤ ell x by omega)
  have next := step cfg seed half (by omega) (j:=ell x) (by omega) le_rfl
    times ok len pass ht dr close
  simp only [zero_add] at next
  refine ⟨⟨next.balance,?_,next.lower,next.pos,next.up,next.debit.1,?_⟩,?_,by omega,
    by omega,?_,by omega⟩
  · rw [Nat.cast_succ]
    linarith only [next.width,show 0 ≤ Z*(ell x:ℝ)^2 by positivity]
  · rw [Nat.cast_succ]
    linarith only [next.debit.2,show 0 ≤ R*(ell x:ℝ)^2 by positivity]
  · have bd : (w:ℝ) ≤ 2*x-2*d := by rw [eq];exact Nat.floor_le (by linarith [cfg.small,cfg.xp])
    have xp := cfg.xp
    have cap := (capacity d n (w-n) dp).1
    have u := ell_bound (by linarith : 0 ≤ x) (n:=d+n+(w-n)) (by
      rw [show d+n+(w-n) = d+w by omega,Nat.cast_add]
      linarith [Nat.cast_nonneg (α:=ℝ) d])
    have v := ell_bound (by linarith : 0 ≤ x) (n:=w-n-1) ((Nat.cast_le.mpr
      (by omega : w-n-1 ≤ w)).trans (by linarith [Nat.cast_nonneg (α:=ℝ) d]))
    omega
  · refine (mono ?_).trans many
    have m' : ((w-n:ℕ):ℝ) ≤ n+1 := by exact_mod_cast (show w-n ≤ n+1 by omega)
    have p := one_le_mul_of_one_le_of_one_le rp (one_le_pow₀ (n:=2) l)
    unfold credit
    rw [Nat.cast_succ]
    linarith only [m',p]

end ThinMatmul.Border.Grow.Steer
end
