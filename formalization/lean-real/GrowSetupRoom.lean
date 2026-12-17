import GrowSetupSize
/-! The root can be shorter than the ambient scale. Mesh and packing
charges are bounded with respect to that scale throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Grow
open Real Paired Fine
open Rate (ell)
noncomputable section
variable {δ c x K : ℝ} {t n q j I ℓ : ℕ} {a : Tail.Jobs}


theorem Partition.ceiling (h : Partition x c n q j) : 2+x ≤ pow (ell x) := by
  have p : 0 < 2+x := by linarith [h.base]
  have e := mono (Nat.le_ceil (Rate.h x))
  unfold Rate.h pow at e
  rw [rpow_logb (by norm_num) (by norm_num) p] at e
  exact e

theorem Partition.headroom (h : Partition x c n q j) : 64*x ≤ (Fine.bound (ell x):ℝ) := by
  have eq : 64 = pow 6 := by norm_num [pow]
  rw [bound_eq,eq]
  have e := mul_le_mul_of_nonneg_left (show x ≤ pow (ell x) by linarith [h.ceiling]) (pos 6).le
  rw [←prod] at e
  exact e.trans (mono (by linarith [big h.hi]))

namespace Partition
theorem band_size (h : Partition x c n q j) :
    2*(band n:ℝ)+2 ≤ pow (2*ell x) := by
  have hn := h.small
  have w : (band n:ℝ) ≤ 4*n := by
    exact_mod_cast (show band n ≤ 4*n by
      unfold band; have := (Tail.Toss.mesh_size n hn).2;omega)
  have v := mono (show 6+(ell x:ℝ) ≤ 2*ell x by linarith [big h.hi])
  rw [prod,show pow 6=64 by norm_num [pow]] at v
  linarith only [w,h.size,h.base,h.ceiling,v]

theorem area_bound (h : Partition x c n q j)
    (hm : t ≤ 2*(n*2^((n-1).log2+1))) :
    (t:ℝ)+1 ≤ pow (3*ell x) := by
  have hn := h.small
  have ht : (t:ℝ) ≤ 2*(n*(2*(n:ℝ))) := by
    exact_mod_cast hm.trans (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_left n (Tail.Toss.mesh_size n hn).2))
  have nmax : (n:ℝ) ≤ 2*pow (ell x) := by linarith [h.size,h.ceiling]
  have v := mono (show 6+((ell x:ℝ)+ell x) ≤ 3*ell x by linarith [big h.hi])
  rw [prod,prod,show pow 6=64 by norm_num [pow]] at v
  nlinarith only [v,ht,pow_le_pow_left₀ (Nat.cast_nonneg _) nmax 2,
    one_le_pow₀ (unit (Nat.cast_nonneg (α:=ℝ) (ell x))) (n:=2)]

theorem pack_room (h : Partition x c n q j)
    (hm : t ≤ 2*(n*2^((n-1).log2+1))) :
    2*((t:ℝ)+1)*grid (ell x)*pow (4*j*(1+logb 2 (2*(band n:ℝ)+2))) ≤
      height (ell x) j := by
  have s := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity) (band_size h)
  rw [Fine.logs] at s
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (area_bound h hm) (by norm_num : (0:ℝ)≤2))
    (Nat.cast_nonneg _)) (pos _).le).trans ?_
  rw [grid_eq,height_eq,←pone,←prod,←prod,←prod]
  apply mono
  rw [pone]
  have e := mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) j)
  have hj := h.jp
  have hk := big h.hi
  linarith only [e,hj,hk,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) j)]

theorem tax (h : Partition x c n q j) :
    pow (-(j:ℝ))+3*((grid (ell x):ℝ)*Fine.bound (ell x)+1)^3*Fine.cutoff (ell x) ≤ leak (ell x) := by
  have l := big h.hi
  have b : (grid (ell x):ℝ)*Fine.bound (ell x)+1 ≤ pow (15*ell x) := by
    rw [grid_eq,bound_eq,←prod]
    refine le_trans ?_ (mono (show 1+(10*(ell x:ℝ)+4*ell x) ≤ 15*ell x by linarith))
    rw [prod 1,pone]
    linarith only [unit (show 0 ≤ 10*(ell x:ℝ)+4*ell x by positivity)]
  have v : (3:ℝ) ≤ pow (ell x) := by linarith only [five h.hi]
  have u := mul_le_mul_of_nonneg_right (mul_le_mul v (pow_le_pow_left₀ (by positivity) b 3)
    (by positivity) (pos _).le) (pos (-(100*(ell x:ℝ)))).le
  have e : 3*((grid (ell x):ℝ)*Fine.bound (ell x)+1)^3*Fine.cutoff (ell x) ≤ pow (-(4*ell x)) := by
    refine u.trans ?_
    rw [ppower,←prod,←prod]
    apply mono;push_cast;linarith
  refine (add_le_add (mono (neg_le_neg (h.jp))) e).trans ?_
  rw [←two_mul,←pone,←prod,leak]
  apply mono;linarith

end Partition

end
end ThinMatmul.Border.Grow
