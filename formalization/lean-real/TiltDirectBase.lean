import FiniteSeed
import WideInput
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open SmoothOrders IntegralAlgebra IntegralLayers Layer WindowPower ShortListScale
open StoppedList Transpose GroupedCopies GroupedRect.Combine
variable {n d I x y k C m : ℕ}
namespace Data
variable (a : Data I x y k m)
structure WideValid (n d C M : ℕ) : Prop where
  hm : 0 < m
  single : ∀ (i : Input I x y) (j : Input I y k) (o : Input I x k),
    PowerDigits.single a.layout a.X a.key a.slotCode a.rightCode a.outputCode i j o =
      (tower m).D.embed (((m^a.exponent:ℕ):ℤ)*(Target I x y k).coeff i j o)
  pad : a.layout.slots.size ≤ a.layout.orig.size*a.D
  fits : a.layout.orig.size ≤ I*(x*y)
  growth : (a.D:ℝ) ≤ widePad n d M
  positive : 1 ≤ a.D
  fan : a.P ≤ n^C
  steps : a.X.length ≤ n^C
  size : (a.r:ℝ) ≤ area I x y * factor C d
  work : ((I*(y*k)+Sparse.vectorCost a.rightSlots a.Q a.Y.length:ℕ):ℝ) +
    ((a.r+Sparse.vectorCost a.outputSlots a.B a.Z.length:ℕ):ℝ) ≤ area I x y * factor C d
  X : ∀ f ∈ a.X, EdgeBits m (bitCap n C) f
  Y : ∀ f ∈ a.Y, EdgeBits m (bitCap n C) f
  Z : ∀ f ∈ a.Z, EdgeBits m (bitCap n C) f
  scale : a.exponent ≤ bitCap n C

end Data
end ThinMatmul.BudgetTransfer.Flat
