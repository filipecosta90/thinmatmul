import TiltWideList
import PowerSides
import PlainTransfer
import ThinMatmul.GroupedRectSelected

/-! The row count and left work carry the same tilt multiplier through
integer projection. Bits and side-network costs are independent of it. -/
namespace ThinMatmul.BudgetTransfer
open ShortListScale IntegralAlgebra IntegralLayers IntegralList IntegralPlain
open SmoothOrders SingleRun GroupedCopies Transpose BoundedBank
noncomputable section
variable {n d I x y k m q t C M : ℕ}

def tiltMultiplier (n q M C : ℕ) := wideFactor n q M (wideAllowance C)
def wideLimits (n q I x y M C : ℕ) :=
  weightedLimits n q I x y (overhead C) (tiltMultiplier n q M C) (tiltMultiplier n q M C)

theorem tilt_at_least_one : 1 ≤ tiltMultiplier n q M C := by
  unfold tiltMultiplier wideFactor wideAllowance
  exact Real.one_le_rpow (by norm_num) (by positivity)

theorem overhead_big (C : ℕ) : ((3*C+2:ℕ):ℝ) ≤ overhead C := by
  have p := (allow (3*C+2)).1
  unfold overhead
  linarith [Nat.cast_nonneg (α:=ℝ) (3*C+2)]

namespace Seed
open GroupedRect.Combine (Inputs Rows First)
variable (a : Seed n d I x y k C m (C*n) (widePad n d M))

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def WideMap (q t : ℕ) : Prop :=
  (((a.layout.slots.size^t:ℕ):ℝ) ≤
    area (I^t) (x^t) (y^t) * tiltMultiplier n q M C) ∧
  ∀ u v, ∃ L : Network (E m) (Inputs u v (I^t) (x^t) (y^t))
        (Rows u v (I^t) (x^t) (y^t) (a.layout.slots.size^t)),
      First (a.wideList t) L ∧
      Allowed (fun z => Height (orders m) z (2^(bitCap n C))) L.gates ∧
      (L.cost:ℝ) ≤ (u:ℝ)*v*area (I^t) (x^t) (y^t) * tiltMultiplier n q M C

theorem wide_source (hn : 513 ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (h : a.Small) (left : a.WideMap q t) :
    Nonempty (Source (wideLimits n q (I^t) (x^t) (y^t) M C)
      (I^t) (x^t) (y^t) (k^t) m) := by
  let bit (b : ℕ) (z : E m) := Height (orders m) z (2^b)
  obtain ⟨V,Z,av,az,rv,rz,terms,work⟩ := a.power_sides p s (bit (bitCap n C)) h.Y h.Z
  obtain ⟨hl,hv,_,he⟩ := bit_cost (C:=C) (j:=0) hn p (Nat.zero_le _)
  have more {i j : ℕ} {z : E m} (le : i ≤ j) (w : bit i z) : bit j z :=
    w.weaken (Nat.pow_le_pow_right (by decide) le)
  have ar := area_pos (I:=I^t) (x:=x^t) (y:=y^t)
  have inc := mul_le_mul_of_nonneg_left (raise_cost (overhead_big C) q) ar
  have pos := (Nat.cast_nonneg (α := ℝ) _).trans (overhead_big C)
  have one := one pos (Φ n)
  refine ⟨⟨_,_,total a.X a.Y a.Z*t,Nat.le_floor (terms.trans inc),?_,
    (Nat.mul_le_mul_right t h.scale).trans he,a.wideList t,a.wide_valid t,?_⟩⟩
  · apply Nat.le_floor
    rw [mul_right_comm]
    exact left.1.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans left.1) one)
  · intro u v _
    obtain ⟨L,ok,legal,bill⟩ := left.2 u v
    let B : GroupedRect.Combine.Batch (a.wideList t) u v := ⟨L,V,Z,ok,rv,rz⟩
    have vec := work.trans inc
    refine ⟨B,⟨fun c i e => more hl (legal c i e),fun c i e => more hv (av c i e),
      fun c i e => more hv (az c i e)⟩,?_,?_,?_⟩
    · exact Nat.le_floor (bill.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans bill) one))
    · exact Nat.le_floor ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans vec)
    · exact Nat.le_floor ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans vec)

end Seed

open GroupedRect.Combine
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

theorem assemble_wide (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (a : Three n d M)
    (h : SmallSeeds a I x y k C (C*n) (widePad n d M))
    (first : ∀ m (b : Seed n d I x y k C m (C*n) (widePad n d M)), b.Small → b.WideMap q t) :
    ∃ (r e : ℕ) (F : ListForm ℤ (Target (I^t) (x^t) (y^t) (k^t)) r e),
      F.multiple id 1 ∧ WeightedCosts n q (finalCost C)
        (tiltMultiplier n q M C) (tiltMultiplier n q M C) F := by
  obtain ⟨ps,b⟩ := IntegralPlain.three_run
    (B:=wideLimits n q (I^t) (x^t) (y^t) M C)
    (I:=I^t) (x:=x^t) (y:=y^t) (z:=k^t) a hn hm (roots p).1 (roots p).2
    (by
      intro j m w ord size num
      obtain ⟨u,small⟩ := h j m w ord size num
      exact u.wide_source hn p s small (first m u small))
  have pos := (Nat.cast_nonneg (α := ℝ) _).trans (overhead_big C)
  have fit : k^t ≤ min (x^t) (y^t) := le_min
    (Nat.pow_le_pow_left (le_min_iff.mp s.fits).1 _) (Nat.pow_le_pow_left (le_min_iff.mp s.fits).2 _)
  exact ⟨_,_,merge ps,b.exact_list,weighted_cost (zero_le_one.trans tilt_at_least_one)
    tilt_at_least_one hn p.many pos fit b⟩

end
end ThinMatmul.BudgetTransfer
