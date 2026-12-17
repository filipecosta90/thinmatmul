import GrowReward
import Flex
import OcMultiLaw

/-! Each rounded transition inherits the adaptive bounds.
The paired time budget controls the largest possible increase on any leg. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ThinMatmul.Border.Grow
open Real Paired
open Fine (lg grid)
open Rate (ell)
open Tail.Toss (wide)
open Tail.Toss.Root (factor slope occupation Pass)
variable {δ ρ A B M R x T : ℝ} {d s w i t : ℕ} {V W : Box} {a : Tail.Jobs} {b : List Bool}

theorem point_error {L : ℕ} (hr : 1 ≤ R) (hl : 16 ≤ L)
    (ht : (t:ℝ) ≤ R*L)
    (dr : (t:ℝ)*(14*Grid.loss (grid L)) ≤ 1/2)
    (close : Close (grid L) t V W (scores a b)) (j : Fin 3) :
    |lg (W j)-lg (V j)-scores a b j| ≤ 12*R*(L:ℝ)^2 := by
  have e := (close j).2.trans dr
  have l : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have p := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (n:=2) l)
  have u := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) L)
  have w := mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (Nat.cast_nonneg (α:=ℝ) L)
  have log : logb 2 (grid L) = 10*L := Fine.grid_log
  unfold Grid.debit at e
  rw [log] at e
  rw [abs_le] at e ⊢
  unfold lg
  split at e <;> constructor <;> linarith only [e.1,e.2,p,u,w]

theorem score_upper {n : ℕ}
    (step : a.map Prod.fst = Dyadic.times ℝ (wide n))
    (ok : ∀ q ∈ a, 0 < q.1 ∧ 2*q.1 ≤ 1)
    (len : b.length = (Tail.moves a).length) (j : Fin 3) :
    scores a b j ≤ 4*(n:ℝ) := by
  refine (bits_bound a ok b len j none).2.trans ?_
  have e := Global.region_split ((n-1).log2+1) 0 n
  rw [Nat.zero_add,Dyadic.schedule,List.nil_append] at e
  rw [step,wide,e]
  exact mul_le_mul_of_nonneg_left (Global.region_sum _ _ _) (by norm_num)

theorem advance
    (g : Flex.Good δ ρ (ell x) A B d s w i V T)
    (sc : Flex.Scale δ (factor δ) (12*R) A B M)
    (hr : 1 ≤ R) (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*(ell x:ℝ)^3 ≤ d) (wl : d ≤ w) (hl : 16 ≤ ell x)
    (up : ∀ j, lg (V j) ≤ 5*((d:ℝ)+s))
    (step : a.map Prod.fst = Dyadic.times ℝ (wide (Flex.n d s w)))
    (ok : ∀ q ∈ a, 0 < q.1 ∧ 2*q.1 ≤ 1)
    (ht : (t:ℝ) ≤ R*ell x)
    (dr : (t:ℝ)*(14*Grid.loss (grid (ell x))) ≤ 1/2)
    (len : b.length = (Tail.moves a).length)
    (pass : Pass (Flex.n d s w) (Flex.σ ρ d s w V) (slope δ) (factor δ) (ell x) a b)
    (close : Close (grid (ell x)) t V W (scores a b)) :
    Flex.Good δ ρ (ell x) A B d (s+Flex.n d s w) (w-Flex.n d s w) (i+1) W
      (T+occupation a b) ∧
    (∀ j, lg (W j) ≤ 5*((d:ℝ)+↑(s+Flex.n d s w))) ∧ ∀ j, 0 < W j := by
  have l : 1 ≤ (ell x:ℝ) := by exact_mod_cast (show 1 ≤ ell x by omega)
  have duration : Tail.Toss.length (a.map Prod.fst) = Flex.n d s w := by
    have eq := Occupancy.times_total (Flex.n d s w)
    rw [Tail.Toss.times,List.map_reverse,List.sum_reverse] at eq
    rw [step]
    exact eq
  have bound := point_error hr hl ht dr close
  refine ⟨g.step sc lo hi big wl l duration pass ?_,?_,fun j => (close j).1⟩
  · intro j
    have q := bound (Global.rewardLeg j)
    unfold scores at q
    rw [bits_score a ok b len j none] at q
    exact q
  intro j
  have dp := sc.dp
  have small : slope δ ≤ 1 := by
    unfold Tail.Toss.Root.slope
    nlinarith [sc.du]
  have h := sc.gain (s:=s) big wl l
  have cost : 12*R*(ell x:ℝ)^2 ≤ Flex.n d s w := by
    have f := zero_lt_one.trans_le sc.cp
    linarith only [h,mul_le_mul_of_nonneg_right small
      (Nat.cast_nonneg (α:=ℝ) (Flex.n d s w)),
      show 0 ≤ factor δ*ell x by positivity,
      show 0 ≤ Flex.c δ*Flex.n d s w by unfold Flex.c;positivity]
  rw [Nat.cast_add]
  linarith only [up j,(abs_le.mp (bound j)).2,cost,score_upper step ok len j]

end ThinMatmul.Border.Grow
