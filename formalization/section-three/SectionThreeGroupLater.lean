import SectionThreeGroupRule
import GrowSetup

/-! After the first halving, elapsed time s is at least the next
root length n. Thus each group has length L + ceil(n / (D L))
until the last. The ceiling gives the exact number of strips. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Grow.Half
open Real Paired Fine
open Rate (ell)
variable {c : ℝ}

theorem later_parts (cp : 0<c) (cu : c≤1) :
    ∃ K : ℝ, 1≤K ∧ ∀ {x:ℝ} {n s:ℕ}, n≤s → 128≤x → 16≤ell x →
      K*(ell x:ℝ)^3 ≤ n → (n:ℝ)≤x →
      let j := groupLength (ell x) (⌈12000/c⌉₊*ell x) s n
      let q := ⌈(n:ℝ)/j⌉₊
      (q:ℝ) ≤ K*ell x ∧ Partition x c n q j := by
  let D : ℕ := ⌈12000/c⌉₊
  have hD : 12000 ≤ (D:ℝ)*c := (div_le_iff₀ cp).mp (Nat.le_ceil _)
  have du : (4:ℝ) ≤ D := by
    linarith only [hD,mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) D) cu]
  have dp : (0:ℝ)<D := by linarith
  refine ⟨(D:ℝ)^2,by nlinarith,?_⟩
  intro x n s ns hx hl low top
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
  let j := groupLength (ell x) q s n
  have full : j = ell x+ceilRatio n q := by unfold j groupLength;rw [min_eq_right ns]
  have qpos : 0 < q := Nat.cast_pos.mp qq
  have ge : (n:ℝ)≤(q:ℝ)*j := by
    rw [full,ceilRatio_eq _ qpos,Nat.cast_add,mul_add,mul_comm (q:ℝ) (↑⌈(n:ℝ)/q⌉₊)]
    exact ((div_le_iff₀ qq).mp (Nat.le_ceil ((n:ℝ)/q))).trans
      (le_add_of_nonneg_left (by positivity))
  have qj : (q:ℝ)≤j := by
    apply le_of_mul_le_mul_left _ qq
    rw [←sq]
    exact sqb.trans ge
  have up : (q:ℝ)*j ≤ 2*n := by
    have e : ell x+1 ≤ q := by exact_mod_cast (show (ell x:ℝ)+1 ≤ q by linarith)
    have u : q*j ≤ q*q+n := by
      rw [full,Nat.mul_add]
      have price := Nat.mul_le_mul_left q e
      rw [Nat.mul_add,Nat.mul_one] at price
      unfold ceilRatio
      have := Nat.mul_div_le (n+q-1) q
      omega
    have b : (q:ℝ)*j ≤ q*(q:ℝ)+n := by exact_mod_cast u
    linarith
  have budget : 4000*((q:ℝ)+j)*ell x ≤ c*n := by
    apply le_of_mul_le_mul_left _ dp
    have e : (D:ℝ)*(4000*((q:ℝ)+j)*ell x) = 4000*((q:ℝ)^2+q*j) := by
      rw [eq]; ring
    rw [e,←mul_assoc]
    linarith only [sqb,up,mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α:=ℝ) n)]
  let k := ⌈(n:ℝ)/j⌉₊
  have jp := lt_of_lt_of_le qq qj
  have count : (k:ℝ) ≤ q := by
    apply Nat.cast_le.mpr
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ jp).mpr ge
  have exactCount : (n:ℝ) ≤ (k:ℝ)*j := (div_le_iff₀ jp).mp (Nat.le_ceil _)
  have kp : (1:ℝ) ≤ k := by
    exact_mod_cast (show 1≤k from Nat.ceil_pos.mpr (div_pos (by linarith) jp))
  refine ⟨count.trans ?_,hx,hl,pn,top,cu,kp,ql.trans qj,count.trans qn,?_,?_,?_⟩
  · rw [eq]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · exact_mod_cast exactCount
  · exact (mul_le_mul_of_nonneg_right count jp.le).trans up
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left count _) (by norm_num : (0:ℝ)≤4000)) (Nat.cast_nonneg _)) budget

end ThinMatmul.Border.Grow.Half
