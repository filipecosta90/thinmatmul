import SectionThreeHalfGroups

/-! Local grid bounds, with the bundle length now chosen independently
at each step. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Grow.Half
open Real Paired Fine
open Rate (ell)
noncomputable section
variable {x : ℝ} {t n q j I : ℕ} {a : Tail.Jobs}

structure Local (x : ℝ) (n q j : ℕ) : Prop where
  base : 128 ≤ x
  hi : 16 ≤ ell x
  small : 2 ≤ n
  size : (n:ℝ) ≤ x
  qp : (1:ℝ) ≤ q
  jp : 4*(ell x:ℝ) ≤ j
  count : (q:ℝ) ≤ n
  reserve : 4000*((q:ℝ)+j)*ell x ≤ n

theorem Local.ceiling (h : Local x n q j) : 2+x ≤ pow (ell x) := by
  have p : 0 < 2+x := by linarith [h.base]
  have e := mono (Nat.le_ceil (Rate.h x))
  unfold Rate.h pow at e
  rw [rpow_logb (by norm_num) (by norm_num) p] at e
  exact e

theorem Local.headroom (h : Local x n q j) : 64*x ≤ (Fine.bound (ell x):ℝ) := by
  have eq : 64 = pow 6 := by norm_num [pow]
  rw [bound_eq,eq]
  have e := mul_le_mul_of_nonneg_left (show x ≤ pow (ell x) by linarith [h.ceiling]) (pos 6).le
  rw [←prod] at e
  exact e.trans (mono (by linarith [big h.hi]))

namespace Local
theorem band_size (h : Local x n q j) :
    2*(band n:ℝ)+2 ≤ pow (2*ell x) := by
  have hn := h.small
  have w : (band n:ℝ) ≤ 4*n := by
    exact_mod_cast (show band n ≤ 4*n by
      unfold band; have := (Tail.Toss.mesh_size n hn).2;omega)
  have v := mono (show 6+(ell x:ℝ) ≤ 2*ell x by linarith [big h.hi])
  rw [prod,show pow 6=64 by norm_num [pow]] at v
  linarith only [w,h.size,h.base,h.ceiling,v]

theorem area_bound (h : Local x n q j)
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

theorem pack_room (h : Local x n q j)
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

theorem tax (h : Local x n q j) :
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

theorem stored (h : Local x n q j) (hI : pow ((n:ℝ)/2) ≤ I) :
    (grid (ell x):ℝ)*Grid.capacity (grid (ell x)) (height (ell x) j) ≤
      (I:ℝ)*survival (grid (ell x)) (Fine.cutoff (ell x))^q := by
  have val : pow (2*((n:ℝ)/4)) ≤ I := by rw [show 2*((n:ℝ)/4)=(n:ℝ)/2 by ring]; exact hI
  refine le_trans ?_ (cushion h.hi val le_rfl)
  have fg := grid_fine h.hi
  have cap : (Grid.capacity (grid (ell x)) (height (ell x) j):ℝ) ≤
      (2*(grid (ell x):ℝ)*height (ell x) j)^3 := by
    exact_mod_cast Global.raw_capacity (show 0 < grid (ell x) by omega) (height (ell x) j)
  refine (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)).trans ?_
  rw [grid_eq,height_eq,←pone,←prod,←prod,ppower,←prod]
  apply mono
  have u := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (ell x)) h.qp
  have v : 0 ≤ (j:ℝ)*ell x := by positivity
  unfold coarse
  push_cast
  linarith only [h.reserve,u,v,big h.hi]

theorem losses (h : Local x n q j) (ht : t ≤ q) :
    (t:ℝ)*(14*Grid.loss (grid (ell x))) ≤ 1/2 := by
  have g := grid_fine h.hi
  rw [Grid.loss,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
  have z : pow (1+4*ell x) ≤ pow (10*ell x) := mono (by linarith [big h.hi])
  rw [prod,pone,←bound_eq,←grid_eq] at z
  linarith only [z,h.headroom,(Nat.cast_le.mpr ht).trans h.count,h.size,h.base]


theorem cell (h : Local x n q j) (hi : pow ((n:ℝ)/2) ≤ I)
    (len : (Tail.moves a).length ≤ 2*(n*2^((n-1).log2+1))) :
    Cell (grid (ell x)) (height (ell x) j) (Fine.bound (ell x)) (band n)
      I q (Fine.cutoff (ell x)) (leak (ell x)) a j := by
  have l := big h.hi
  have p := h.jp
  have k : (1:ℝ) ≤ j := by linarith
  have u := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (ell x)) k
  refine ⟨grid_fine h.hi,?_,?_,(pos _).le,?_,(pos _).le,h.stored hi,h.pack_room len,h.tax⟩
  · apply pow_dvd_pow
    exact_mod_cast (show 10*(ell x:ℝ) ≤ 500*j*ell x by linarith)
  · have b := h.band_size.trans (mono (show 2*(ell x:ℝ) ≤ 500*j*ell x by linarith))
    rw [←height_eq] at b
    exact_mod_cast b
  exact (mono (by linarith : -(100*(ell x:ℝ)) ≤ 0)).trans_eq pzero

end Local
end
end ThinMatmul.Border.Grow.Half
