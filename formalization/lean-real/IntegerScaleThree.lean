import IntegerScaleStep

/-! The three stages take scales n, child n, child (child n), with
each depth computed by one log2 on a natural number and one division.
Every such triple of certified lists yields the required signed program. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerScale
open Cascade ShortListScale BudgetTransfer Real Filter
noncomputable section
variable {W a b n q M L D H : ℕ} {x y δ A C K : ℝ}

structure Plan (a b W L D n M : ℕ) (A C K x : ℝ) where
  y : ℝ
  z : ℝ
  w : ℝ
  P : Formula
  Q : Formula
  R : Formula
  first : Step a b W L D n M A C K x y P
  second : Step a b P.I L D (child n) 0 A C K y z Q
  third : Step a b Q.I L D (child (child n)) 0 A C K z w R

def Signed (a b n q M H : ℕ) (x : ℝ) :=
  ∃ k : ℕ, 0 < k ∧ ∃ P : Rect (ratio a b) x k, P.Correct ∧
    Cost P (wideFactor n q M H) (discount n q M) ∧
    κ (ratio a b)*x + 2*κ (ratio a b)*M*q - H*q ≤ logb 2 k

theorem Plan.signed (p : Plan a b W L D n M A C K x)
    (hd : 0 < δ) (lo : δ ≤ ratio a b) (hi : ratio a b ≤ 1-δ)
    (hn : 513 ≤ n) (hs : 513 ≤ child n) (hc : 513 ≤ child (child n))
    (g : Bounds δ A C K) (allow : 1+3*C ≤ H) :
    Signed a b n (depth L D n W) M H x := by
  have u := p.first.level hn g.one g.margin
  have v := p.second.level hs g.one g.margin
  have w := p.third.level hc g.one g.margin
  have j := child_eq (show 0 < n by omega)
  have e := child_eq (show 0 < child n by omega)
  rw [j] at v
  rw [e,j] at w hc
  obtain ⟨k,kp,P,ok,cost,wide⟩ := u.three v w hd lo hi g.outer g.scale g.spare hc
  refine ⟨k,kp,P,ok,enlarge cost (zero_le_one.trans (width_one (by positivity))) discount_pos ?_ le_rfl,?_⟩
  · unfold wideFactor
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by linarith only [g.outer,g.scale,allow]) (by positivity)) _
  exact le_trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right allow (Nat.cast_nonneg _)) _) wide

structure Uniform (δ A C K : ℝ) (L D H N : ℕ) : Prop where
  bounds : Bounds δ A C K
  fee : 1+3*C ≤ H
  levels : ∀ n ≥ N, Ready δ A C K L D n ∧ Ready δ A C K L D (child n) ∧
    Ready δ A C K L D (child (child n))

theorem uniform (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    ∃ A C K : ℝ, ∃ D H N : ℕ, Uniform δ A C K L D H N := by
  obtain ⟨A,C,K,D,ok,ready⟩ := supply hd hh hl
  have grow : Tendsto child atTop atTop := grows.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using (child_eq hn).symm)
  obtain ⟨N,h⟩ := eventually_atTop.1
    (ready.and ((grow.eventually ready).and (grow.eventually (grow.eventually ready))))
  exact ⟨A,C,K,D,⌈1+3*C⌉₊,N,ok,Nat.le_ceil _,h⟩

variable {N : ℕ}

theorem Uniform.plan (r : Uniform δ A C K L D H N)
    (hn : N ≤ n) (p : 0 < a+b) (wp : 0 < W) (area : vol x = W)
    (lo : δ ≤ ratio a b) (hi : ratio a b ≤ 1-δ) (room : 3*(n:ℝ)*Φ n ≤ x)
    (hm : M^2 ≤ n) : Nonempty (Plan a b W L D n M A C K x) := by
  obtain ⟨u,v,w⟩ := r.levels n hn
  obtain ⟨y,P,h⟩ := u.2 a b W p wp x area lo hi room M hm
  have one := (h.level u.1 r.bounds.one r.bounds.margin).room
  rw [← child_eq (show 0 < n by have := u.1; omega)] at one
  obtain ⟨z,Q,i⟩ := v.2 a b P.I p h.family.fits.copies y h.fill.size lo hi one 0 (by simp)
  have two := (i.level v.1 r.bounds.one r.bounds.margin).room
  rw [← child_eq (show 0 < child n by have := v.1; omega)] at two
  obtain ⟨x',R,j⟩ := w.2 a b Q.I p i.family.fits.copies z i.fill.size lo hi two 0 (by simp)
  exact ⟨⟨y,z,x',P,Q,R,h,i,j⟩⟩

end
end ThinMatmul.IntegerScale
