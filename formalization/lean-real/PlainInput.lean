import BitCost
import SingleFactor
import PathHeight
import PlainLimits

/-!
# The bit costs of the actual stopped formula

Only the sizes of the one-factor *edges* and the clearing exponent
are assumed. In particular the bit bound of the first network does
not contain the tensor power t. Its packet decoder is additive.
-/
namespace ThinMatmul.BudgetTransfer
open ShortListScale IntegralLayers IntegralAlgebra IntegralPlain SmoothOrders
open GroupedCopies
noncomputable section
variable {I x y k m n q t d C : ℕ}

def overhead (C : ℕ) := allowance (3*C+2)+5000
def bitCap (n C : ℕ) := 2^(C*Φ n)

namespace Seed
section
variable {W : ℕ} {padLimit : ℝ} (a : Seed n d I x y k C m W padLimit)

structure Small : Prop where
  X : ∀ f ∈ cleared a.X, EdgeBits m (bitCap n C) f
  Y : ∀ f ∈ cleared a.Y, EdgeBits m (bitCap n C) f
  Z : ∀ f ∈ cleared a.Z, EdgeBits m (bitCap n C) f
  scale : total a.X a.Y a.Z ≤ bitCap n C

end
variable (a : Seed n d I x y k C m)

theorem source (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Small) :
    Nonempty (Source (limits n q (I^t) (x^t) (y^t) (overhead C))
      (I^t) (x^t) (y^t) (k^t) m) := by
  classical
  let A := overhead C
  let bit (b : ℕ) (z : E m) := Height (orders m) z (2^b)
  obtain ⟨L,edge,vr,vd,ok⟩ := a.prepare hn hc p s (bit (bitCap n C)) (bit (bitCap n C)) h.X h.Y h.Z
  obtain ⟨hl,hv,hp,he⟩ := bit_cost hn p L.depth
  have more {i j : ℕ} {z : E m} (le : i ≤ j) (w : bit i z) : bit j z :=
    w.weaken (Nat.pow_le_pow_right (by decide) le)
  have bits : ∀ j, bit ⌊factor A q⌋₊ (L.table.scalar L.fs.length j) := fun j =>
    more hp (scalar_bits a.hm size L.layout L.fs L.bands L.ports n (Stage.rate n d) edge j)
  have cost := L.restricted hn hc p (bit (bitCap n C)) (bit ⌊factor A q⌋₊) edge
    (fun c i e => more hv (vr c i e)) (fun c i e => more hv (vd c i e)) bits
  have up (l : ℕ) : factor (allowance (3*C+2)) l ≤ factor A l :=
    raise_cost (by unfold A overhead; linarith) _
  have ar := area_pos (I:=I^t) (x:=x^t) (y:=y^t)
  refine ⟨⟨_,_,total a.X a.Y a.Z*t,?_,?_,(Nat.mul_le_mul_right t h.scale).trans he,
    L.formula,ok,?_⟩⟩
  · exact Nat.le_floor (cost.terms.trans (mul_le_mul_of_nonneg_left (up q) ar))
  · exact Nat.le_floor (cost.extra.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (up _) ar) saving_pos))
  · intro u v room
    obtain ⟨N,l,r,o,bill,vec⟩ := cost.networks u v room
    have upper := vec.trans (mul_le_mul_of_nonneg_left (up _) ar)
    refine ⟨N,⟨fun c i e => more hl (l c i e),r,o⟩,?_,?_,?_⟩
    · exact Nat.le_floor (bill.trans (mul_le_mul_of_nonneg_left (up _)
        (mul_nonneg (by positivity) ar)))
    · exact Nat.le_floor ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans upper)
    · exact Nat.le_floor ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans upper)

end Seed
end
end ThinMatmul.BudgetTransfer
