import FlexAPI

/-! Initial panel and the constants used when the remaining interval
count first drops below the initial logarithmic panel size. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)
variable {δ ρ L A B M C K T : ℝ} {d s w i : ℕ} {V W : Box}
open Fine (pow size goal left right)
variable {x E : ℝ}

structure EndScale (δ A B M E : ℝ) : Prop where
  ep : 1 ≤ E
  steer : 12*A^2 ≤ δ^2*M
  debit : 6*(10*B+5+E) ≤ δ*M

theorem Scale.extend (sc : Scale δ C K A B M) (ep : 1 ≤ E) :
    ∃ N : ℝ, M ≤ N ∧ Scale δ C K A B N ∧ EndScale δ A B N E := by
  let N := max M (6*(10*B+5+E)/δ)
  have dp := sc.dp
  have cp : 0 ≤ c δ := by unfold c;positivity
  have grow : M ≤ N := le_max_left ..
  have dr := sc.clip.trans (mul_le_mul_of_nonneg_left grow (sq_nonneg δ))
  refine ⟨N,grow,⟨sc.dp,sc.du,sc.cp,sc.kp,sc.ap,sc.bp,sc.mp.trans grow,sc.steer,
    sc.drift.trans grow,dr,sc.lower.trans (mul_le_mul_of_nonneg_left grow cp),sc.loss⟩,
    ep,by linarith only [dr],?_⟩
  rw [mul_comm δ,← div_le_iff₀ dp]
  exact le_max_right ..

theorem initial (sc : Scale δ C K A B M) (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*L^3 ≤ (d:ℝ)) (l : 16 ≤ L) (room : 16*(d:ℝ) ≤ x)
    (init : Fine.Seed V ρ d (2*d) (c δ))
    (row : V 1 = size (left ρ d)) (col : V 2 = size (right ρ d)) :
    Good δ ρ L A B d 0 ⌊2*x-2*d⌋₊ 0 V 0 ∧ ∀ j, lg (V j) ≤ 5*(d:ℝ) := by
  have dp := sc.dp
  have rl : 0 ≤ ρ := by linarith
  have ru : 0 ≤ 1-ρ := by linarith
  have l1 : 1 ≤ L := by linarith
  have d1 : 1 ≤ (d:ℝ) := (one_le_mul_of_one_le_of_one_le
    (show 1 ≤ M by linarith [sc.mp]) (one_le_pow₀ l1)).trans big
  have v : d ≤ ⌊2*x-2*d⌋₊ := Nat.le_floor (by linarith)
  have a : lg (V 1) ≤ 2*(1-ρ)*d+1 := by
    rw [row]
    exact Fine.side_max (show 0 ≤ left ρ d by unfold left;positivity)
  have b : lg (V 2) ≤ 2*ρ*d+1 := by
    rw [col]
    exact Fine.side_max (show 0 ≤ right ρ d by unfold right;positivity)
  have hz : |z ρ d 0 V| ≤ 1 := by
    rw [z,Nat.cast_zero,abs_le]
    constructor <;> linarith only [b,init.right]
  refine ⟨⟨?_,?_,?_,?_⟩,fun j => (init.size j).2.trans (by linarith)⟩
  · rw [Nat.add_zero,min_eq_left v]
    exact hz.trans (one_le_mul_of_one_le_of_one_le sc.ap
      ((sqrt_one.symm.le).trans (sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le l1 d1))))
  · rw [Nat.cast_zero,abs_le]
    constructor <;> linarith only [a,b,init.left,init.right]
  · have eq : |2*ρ-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have w : |(2*ρ-1)*z ρ d 0 V| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) eq).trans hz
    have k : 0 ≤ c δ := by unfold c;positivity
    rw [Nat.cast_zero]
    linarith only [(abs_le.mp w).1,(init.size 0).1,
      mul_nonneg k (Nat.cast_nonneg (α:=ℝ) d)]
  · intro j
    rw [Nat.cast_zero,add_zero]
    exact (init.size j).1

end ThinMatmul.Border.Flex
