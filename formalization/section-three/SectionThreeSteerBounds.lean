import SectionThreeSteerState
import SectionThreeSteerFlexControl

/-! Both first and later roots have the same steering rule. The
first root reserves ℓ ordinary rounds to pay for its finer grouping. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ThinMatmul.Border.Grow.Steer
open Paired Real
open Fine (lg pow size prod pos mono right left grid)
open Rate (ell)
open Tail.Toss (κ)
open Tail.Toss.Root (factor slope occupation Pass)
variable {δ R A Z D x ρ T Δ : ℝ} {d s w i n t j : ℕ} {V W : Box}
    {a : Tail.Jobs} {b : List Bool}
variable (h : Config δ R A Z D x ρ d)
include h

omit h in
theorem square_seed (row : V 1 = size (left (1/2) d)) (col : V 2 = size (right (1/2) d)) :
    V 1 = 2^d ∧ V 2 = 2^d := by
  have exactSize : size d = 2^d := by
    rw [size,Fine.npow,show (2:ℝ)^d = ((2^d:ℕ):ℝ) by push_cast;rfl,Nat.ceil_natCast]
  rw [row,col,show left (1/2) d = d by unfold left;ring,
    show right (1/2) d = d by unfold right;ring,exactSize]
  exact ⟨rfl,rfl⟩

/-- A square seed can be unbalanced relative to the desired aspect ratio.
Charge the initial correction once, using at most 2d extra bits. -/
theorem initial (eq : w = ⌊2*x-2*d⌋₊) (dw : d≤w)
    (small : (D+1)*(ell x:ℝ)^3/√x ≤ 1/6)
    (init : Fine.Seed V (1/2) d (2*d) (Flex.c δ))
    (sides : V 1 = 2^d ∧ V 2 = 2^d) :
    State δ R A Z x ρ d 0 w 0 V 0 0 := by
  have l := Fine.big h.hl
  have rl : 0 ≤ ρ := by linarith [h.lo,h.sc.dp]
  have ru : ρ ≤ 1 := by linarith [h.hi,h.sc.dp]
  have dp : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by have := h.dp;omega)
  have xp : 0 < x := by linarith [h.xp]
  have wp' : 0 < w := by have := h.dp;omega
  obtain ⟨low,high⟩ := Flex.window (s:=0) (by simpa using eq : 0+w=⌊2*x-2*d⌋₊) wp'
  rw [Nat.cast_zero] at low high
  have col : lg (V 2) = d := by
    rw [sides.2,lg,Nat.cast_pow,Nat.cast_ofNat,←Fine.npow,Fine.logs]
  refine ⟨?_,?_,?_,init.pos,?_,by simp⟩
  · have paid := (div_le_iff₀ (sqrt_pos_of_pos xp)).mp small
    have cost : (d:ℝ)+1 ≤ √x := by linarith only [dp,paid,h.cap]
    have size : x ≤ w := by linarith only [high,h.small,dp]
    have room : √x ≤ A*√((ell x:ℝ)*w) :=
      (sqrt_le_sqrt (size.trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (show 1 ≤ (ell x:ℝ) by linarith)))).trans
          (le_mul_of_one_le_left (sqrt_nonneg _) h.sc.ap)
    refine le_trans ?_ (cost.trans room)
    rw [Flex.deficit,col,abs_le]
    have gap : 0≤2*x-w := by linarith
    constructor <;> linarith only [high,dp,mul_nonneg rl gap,mul_le_of_le_one_left gap ru]
  · have cap : |Flex.z ρ d 0 V| ≤ d := by
      rw [Flex.z,Nat.cast_zero,col,abs_le]
      constructor <;> linarith only [mul_nonneg rl (Nat.cast_nonneg (α:=ℝ) d),
        mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) d) ru]
    have err : |(2*ρ-1)*Flex.z ρ d 0 V| ≤ d := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)).trans cap
    have cp : 0 ≤ Flex.c δ := by have := h.sc.dp;unfold Flex.c;positivity
    rw [Nat.cast_zero]
    linarith only [dp,(abs_le.mp err).1,(init.size 0).1,mul_nonneg cp (Nat.cast_nonneg (α:=ℝ) d)]
  · intro k
    rw [Nat.cast_zero,add_zero]
    exact (init.size k).1
  · intro k
    rw [Nat.cast_zero,add_zero]
    linarith only [(init.size k).2,dp]

theorem gain (half : n=w/2) (dw : d≤w) (jl : j≤ell x) :
    Flex.c δ*n ≤ slope δ*n - factor δ*ell x - 12*R*j*(ell x:ℝ)^2 ∧
    12*R*j*(ell x:ℝ)^2 ≤ n := by
  have l := Fine.big h.hl
  have cp : 0 ≤ Flex.c δ := by have := h.sc.dp;unfold Flex.c;positivity
  have fp := zero_lt_one.trans_le h.sc.cp
  have rp := h.rp
  have cap : 2*Flex.c δ ≤ slope δ := by
    unfold Flex.c Tail.Toss.Root.slope
    linarith only [mul_le_mul_of_nonneg_left h.sc.du (sq_nonneg δ),sq_nonneg δ]
  have dn : (d:ℝ) ≤ 3*n := by exact_mod_cast (show d≤3*n by have := h.dp;omega)
  have pay := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr jl)
    (by positivity : 0 ≤ 12*R*(ell x:ℝ)^2)
  have cube := show (ell x:ℝ) ≤ (ell x:ℝ)^3 by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1≤(ell x:ℝ) by linarith) (by decide : 1 ≤ (3:ℕ))
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h.sc.lower (by positivity : 0≤(ell x:ℝ)^3),
      mul_le_mul_of_nonneg_left (h.big.trans dn) cp, pay,
      mul_le_mul_of_nonneg_left cube fp.le,mul_le_mul_of_nonneg_right cap
        (Nat.cast_nonneg (α:=ℝ) n)]
  · linarith only [h.big,dn,pay,show 0≤R*(ell x:ℝ)^3 by positivity,
      mul_le_mul_of_nonneg_right h.high (by positivity : 0≤(ell x:ℝ)^3)]

theorem next_width (st : State δ R A Z x ρ d s w i V T Δ)
    (half : n=w/2) (dw : d≤w) (jp : 1≤j)
    (pass : Pass n (Flex.choose δ x ρ Δ w V) (slope δ) (factor δ) (ell x) a b)
    (drift : ∀ k : Tail.Mark, |lg (W (Global.rewardLeg k))-lg (V (Global.rewardLeg k))-
      Tail.bits a b k| ≤ 12*R*j*(ell x:ℝ)^2) :
    κ ρ*(T+occupation a b)-Z*↑(i+j)*(ell x:ℝ)^2-2*d-2 ≤
      lg (W 0)+(2*ρ-1)*Flex.z ρ d (s+n) W := by
  have l := Fine.big h.hl
  have stage : Flex.n d w w = w/2 := min_eq_right (by omega)
  have corr := Flex.steer_correct st.balance h.sc h.lo h.hi h.big dw
    (by linarith : 1 ≤ (ell x:ℝ)) stage (g:=Tail.bits a b none) (f:=Tail.bits a b (some false))
    (R:=occupation a b)
  rw [stage,←half] at corr
  have corrected := corr pass.near pass.corrected
  have dp := h.sc.dp
  have u : |2*ρ-1| ≤ 1 := abs_le.mpr ⟨by linarith [h.lo],by linarith [h.hi]⟩
  have v : |(2*ρ-1)*(lg (W 2)-lg (V 2)-Tail.bits a b (some false))| ≤
      12*R*j*(ell x:ℝ)^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) u).trans (drift (some false))
  have first : |lg (W 0)-lg (V 0)-Tail.bits a b none| ≤ 12*R*j*(ell x:ℝ)^2 := drift none
  have cp := zero_lt_one.trans_le h.sc.cp
  have ap := zero_lt_one.trans_le h.sc.ap
  have charge := mul_le_mul_of_nonneg_right h.sc.loss
    (by positivity : 0≤(j:ℝ)*(ell x:ℝ)^2)
  have cap : (ell x:ℝ) ≤ (j:ℝ)*(ell x:ℝ)^2 :=
    (show (ell x:ℝ) ≤ (ell x:ℝ)^2 by nlinarith).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast jp))
  have price := mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ factor δ+8*A*factor δ+4*A^2)
  have prior := st.width
  unfold Flex.z at prior ⊢
  rw [Nat.cast_add,Nat.cast_add]
  linarith only [prior,corrected,price,charge,(abs_le.mp first).1,(abs_le.mp v).1]

end ThinMatmul.Border.Grow.Steer
end
