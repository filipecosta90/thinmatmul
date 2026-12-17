import FlexEndsInitial

/-! Remaining exponent budget at the terminal root. -/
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

theorem EndScale.room (sc : Scale δ C K A B M)
    (endp : EndScale δ A B M E) (big : M*L^3 ≤ (d:ℝ)) (l : 16 ≤ L)
    (wl : d ≤ 3*w) :
    4*A^2*L ≤ δ^2*w ∧ (10*B+5+E)*L^3 ≤ δ*w/2 := by
  have l1 : 1 ≤ L := by linarith
  have lp := zero_lt_one.trans_le l1
  have dcap : (d:ℝ) ≤ 3*w := by exact_mod_cast wl
  have dp := sc.dp
  have v := big.trans dcap
  have u : M*L ≤ 3*w := (mul_le_mul_of_nonneg_left
    (le_self_pow₀ l1 (by decide : (3:ℕ) ≠ 0)) (by linarith [sc.mp])).trans v
  constructor
  · linarith only [mul_le_mul_of_nonneg_right endp.steer lp.le,
      mul_le_mul_of_nonneg_left u (sq_nonneg δ)]
  · linarith only [mul_le_mul_of_nonneg_right endp.debit (by positivity : 0 ≤ L^3),
      mul_le_mul_of_nonneg_left v dp.le]

theorem Good.finish (h : Good δ ρ L A B d s w i V T)
    (sc : Scale δ C K A B M)
    (endp : EndScale δ A B M E) (big : M*L^3 ≤ (d:ℝ)) (l : 16 ≤ L)
    (wl : d ≤ 3*w)
    (time : (i:ℝ) ≤ 10*L) :
    |z ρ d s V| ≤ δ*w/2 ∧
      B*i*L^2+2+(E+1)*L^3+L ≤ δ*w/2 ∧
      B*i*L^2+2 ≤ (10*B+2)*L^3 := by
  have l1 : 1 ≤ L := by linarith
  have lp := zero_lt_one.trans_le l1
  have dp := sc.dp
  have bp := zero_lt_one.trans_le sc.bp
  obtain ⟨r,t⟩ := endp.room sc big l wl
  have cube := one_le_pow₀ (n:=3) l1
  have line := le_self_pow₀ l1 (by decide : (3:ℕ)≠0)
  have cost : B*i*L^2+2 ≤ (10*B+2)*L^3 := by
    linarith only [cube,mul_le_mul_of_nonneg_left time
      (by positivity : 0 ≤ B*L^2)]
  refine ⟨h.balance.trans ?_,by linarith only [t,cost,line,cube],cost⟩
  apply le_of_sq_le_sq _ (by positivity)
  have side : ((min (d+s) w:ℕ):ℝ) ≤ w := Nat.cast_le.mpr (min_le_right ..)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left side (by positivity : 0 ≤ A^2*L),
    mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) w)]

theorem Good.nonempty (h : Good δ ρ L A B d s w i V T) (sc : Scale δ C K A B M)
    (big : M*L^3 ≤ (d:ℝ)) (l : 16 ≤ L) (j : Fin 3) : 0 < V j := by
  have lp : 0 < L := by linarith
  have mp : 0 < M := by linarith [sc.mp]
  have dpos : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) big
  have dp := sc.dp
  have a : 0 < lg (V j) := lt_of_lt_of_le (by unfold c; positivity) (h.lower j)
  by_contra! no
  rw [lg,show V j = 0 by omega,Nat.cast_zero,Real.logb_zero] at a
  exact (lt_irrefl _ a)

theorem window (eq : s+w=⌊2*x-2*d⌋₊) (p : 0 < w) :
    (w:ℝ) ≤ 2*x-2*d-s ∧ 2*x-2*d-s ≤ (w:ℝ)+1 := by
  have one : 1 ≤ 2*x-2*d := Nat.floor_pos.mp (by rw [←eq];omega)
  have low := Nat.floor_le (zero_le_one.trans one)
  have high := Nat.lt_floor_add_one (2*x-2*d)
  rw [←eq,Nat.cast_add] at low high
  constructor <;> linarith only [low,high]

end ThinMatmul.Border.Flex
