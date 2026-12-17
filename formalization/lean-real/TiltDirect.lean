import TiltDirectFirst
import TiltDirectSides

/-! Execute the direct path at positive tilt. Both the integral list
and its batched networks use just the stored flat data. The construction
does not read the list of grade masks. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5900

namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralLayers IntegralAlgebra IntegralList
open GroupedCopies WindowPower StoppedList
open PowerDigits (wire block tensor)
variable {I x y k m n q t d C M : ℕ} (a : Data I x y k m)

open IntegralPlain SmoothOrders GroupedRect.Combine
open Transpose
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def wideSourceCode (hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (h : a.WideValid n d C M) :
    Emitted (wideLimits n q (I^t) (x^t) (y^t) M C) (I^t) (x^t) (y^t) (k^t) m q := by
  let bit (b : ℕ) (z : E m) := Height (orders m) z (2^b)
  obtain ⟨V,Z,av,az,rv,rz,terms,work⟩ := a.power_sides h p s (bit (bitCap n C)) h.Y h.Z
  obtain ⟨hl,hv,_,he⟩ := bit_cost (C:=C) (j:=0) hn p (Nat.zero_le _)
  have more {i j : ℕ} {z : E m} (le : i ≤ j) (w : bit i z) : bit j z :=
    w.weaken (Nat.pow_le_pow_right (by decide) le)
  have ar := area_pos (I:=I^t) (x:=x^t) (y:=y^t)
  have inc := mul_le_mul_of_nonneg_left (raise_cost (overhead_big C) q) ar
  have op := (Nat.cast_nonneg (α := ℝ) _).trans (overhead_big C)
  have one := one op (Φ n)
  let networks : ∀ u v : ℕ, q ≤ u*v → {N : Batch (a.wideList t) u v //
      CoordinateBatchHeight.Heights (tower m).D N (wideLimits n q (I^t) (x^t) (y^t) M C).leftBits (wideLimits n q (I^t) (x^t) (y^t) M C).rightBits (wideLimits n q (I^t) (x^t) (y^t) M C).outputBits ∧
      N.first.cost ≤ (wideLimits n q (I^t) (x^t) (y^t) M C).first u v ∧ N.right.cost ≤ (wideLimits n q (I^t) (x^t) (y^t) M C).right ∧ N.decode.cost ≤ (wideLimits n q (I^t) (x^t) (y^t) M C).decode} := by
    intro u v _
    obtain ⟨L,_,ok,legal,bill⟩ := a.wide_first hn hm pos p h u v
    let N : Batch (a.wideList t) u v := ⟨L,V,Z,ok,rv,rz⟩
    have vec := work.trans inc
    refine ⟨N,⟨fun c i e => more hl (legal c i e),fun c i e => more hv (av c i e),
      fun c i e => more hv (az c i e)⟩,?_,?_,?_⟩
    · exact Nat.le_floor (bill.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans bill) one))
    · exact Nat.le_floor ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans vec)
    · exact Nat.le_floor ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans vec)
  refine ⟨⟨_,_,a.exponent*t,Nat.le_floor (terms.trans inc),?_,
    (Nat.mul_le_mul_right t h.scale).trans he,a.wideList t,a.wide_valid h t,
    fun u v room => ⟨(networks u v room).1,(networks u v room).2⟩⟩,networks⟩
  have rows := (a.wide_first hn hm pos p h 1 1).property.1
  apply Nat.le_floor
  rw [mul_right_comm]
  exact rows.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans rows) one)

end ThinMatmul.BudgetTransfer.Flat.Data
