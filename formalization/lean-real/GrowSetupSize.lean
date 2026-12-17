import FineSetup
import FlexAPI
/-! Choose exactly D times the mesh logarithm as a group budget.
Ceiling the intervals per group makes the product cover the root. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Grow
open Real Paired Fine
open Rate (ell)
noncomputable section
variable {δ c x K : ℝ} {t n q j I ℓ : ℕ} {a : Tail.Jobs}


structure Partition (x c : ℝ) (n q j : ℕ) : Prop where
  base : 128 ≤ x
  hi : 16 ≤ ell x
  small : 2 ≤ n
  size : (n:ℝ) ≤ x
  rate : c ≤ 1
  qp : (1:ℝ) ≤ q
  jp : 4*(ell x:ℝ) ≤ j
  count : (q:ℝ) ≤ n
  length : n ≤ q*j
  spent : (q:ℝ)*j ≤ 2*n
  room : 4000*((q:ℝ)+j)*ell x ≤ c*n

theorem rates (hd : 0<δ) (hu : δ≤1/4) :
    0 < Flex.c δ ∧ Flex.c δ ≤ 1 := by
  unfold Flex.c
  exact ⟨by positivity, by linarith [pow_le_pow_left₀ hd.le hu 3]⟩

theorem parts (cp : 0<c) (cu : c≤1) :
    ∃ K : ℝ, 1≤K ∧ ∀ {x:ℝ} {n:ℕ}, 128≤x → 16≤ell x →
      K*(ell x:ℝ)^3 ≤ n → (n:ℝ)≤x →
      ∃ q j:ℕ, (q:ℝ) ≤ K*ell x ∧ Partition x c n q j := by
  let D : ℕ := ⌈12000/c⌉₊
  have hD : 12000 ≤ (D:ℝ)*c := (div_le_iff₀ cp).mp (Nat.le_ceil _)
  have du : (4:ℝ) ≤ D := by
    linarith only [hD,mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) D) cu]
  have dp : (0:ℝ)<D := by linarith
  refine ⟨(D:ℝ)^2,by nlinarith,?_⟩
  intro x n hx hl low top
  let q := D*ell x
  have eq : (q:ℝ)=D*(ell x:ℝ) := by unfold q;push_cast;rfl
  have big := big hl
  have ql : 4*(ell x:ℝ) ≤ q := (mul_le_mul_of_nonneg_right du (by positivity)).trans_eq eq.symm
  have qp : (1:ℝ)≤q := by linarith
  have qq : (0:ℝ)<q := by linarith
  have sqb : (q:ℝ)^2 ≤ n := by
    have e : (q:ℝ)^2*ell x ≤ n := by rw [eq];exact le_trans (by ring_nf;exact le_rfl) low
    exact le_trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith : (1:ℝ) ≤ ell x)) e
  have qn : (q:ℝ)≤n := by nlinarith
  have pn : 2≤n := by exact_mod_cast (show (2:ℝ)≤n by linarith)
  let j : ℕ := ⌈(n:ℝ)/q⌉₊
  have ge : (n:ℝ)≤(q:ℝ)*j := by
    rw [mul_comm]
    exact (div_le_iff₀ qq).mp (Nat.le_ceil _)
  have qj : (q:ℝ)≤j := by
    apply le_of_mul_le_mul_left _ qq
    rw [←sq]
    exact sqb.trans ge
  have up : (q:ℝ)*j ≤ 2*n := by
    have u : (j:ℝ) < (n:ℝ)/q + 1 := Nat.ceil_lt_add_one (by positivity)
    have w := mul_le_mul_of_nonneg_left u.le qq.le
    rw [mul_add,mul_div_cancel₀ _ qq.ne'] at w
    linarith
  have budget : 4000*((q:ℝ)+j)*ell x ≤ c*n := by
    apply le_of_mul_le_mul_left _ dp
    have e : (D:ℝ)*(4000*((q:ℝ)+j)*ell x) = 4000*((q:ℝ)^2+q*j) := by
      rw [eq]; ring
    rw [e,←mul_assoc]
    linarith only [sqb,up,mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α:=ℝ) n)]
  refine ⟨q,j,?_,hx,hl,pn,top,cu,qp,ql.trans qj,qn,?_,up,budget⟩
  · rw [eq]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  exact_mod_cast ge

end
end ThinMatmul.Border.Grow
