import FiniteSlots

/-! The stored object contains no functions or abstract types. All runtime
indices are finite ordinals. The validity certificate is proof-only. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open SmoothOrders IntegralAlgebra IntegralLayers Layer WindowPower ShortListScale
open StoppedList Transpose GroupedCopies GroupedRect.Combine
variable {n d I x y k C m : ℕ}

structure Data (I x y k m : ℕ) where
  j : ℕ
  s : ℕ
  u : ℕ
  v : ℕ
  r : ℕ
  P : ℕ
  Q : ℕ
  B : ℕ
  D : ℕ
  exponent : ℕ
  place : Table j (Fin s)
  fromSlot : Table s (Option (Fin j))
  agreement : ∀ a i, fromSlot.read a = some i ↔ place.read i = a
  first : Code m s P
  right : Code m u Q
  output : Code m v B
  keys : Table j (Option (Input I x y))
  ys : Table (GroupedRect.Combine.blocks I y k).size (Fin u)
  zs : Table (GroupedRect.Combine.blocks I x k).size (Fin v)
  target : Table r (Fin s × Fin u × Fin v)
  tests : List (Mask s)

namespace Data
variable (a : Data I x y k m)
def layout : Unpadded.Layout (Fin a.j) (Fin a.s) :=
  ⟨Schedule.fin _,Schedule.fin _,List.nodup_finRange _,List.nodup_finRange _,
    a.place.read,a.fromSlot.read,a.agreement⟩
def X := read (m:=m) a.first
def Y := read (m:=m) a.right
def Z := read (m:=m) a.output
def rightSlots := Schedule.fin a.u
def outputSlots := Schedule.fin a.v
theorem right_nd : a.rightSlots.entries.Nodup := List.nodup_finRange _
theorem output_nd : a.outputSlots.entries.Nodup := List.nodup_finRange _
def key := a.keys.read
def loadY := get (GroupedRect.Combine.blocks I y k) a.ys
def loadZ := get (GroupedRect.Combine.blocks I x k) a.zs
def ports := a.target.read
def bs := a.tests.map Mask.band
noncomputable def bands := a.bs.map RationalStop.real
def slotCode (w : Fin a.r) := (a.ports w).1
def rightCode (w : Fin a.r) (i : Input I y k) :=
  Layer.run a.Y (basis (a.loadY i)) (a.ports w).2.1
def outputCode (o : Input I x k) (w : Fin a.r) :=
  Layer.run a.Z (basis (a.loadZ o)) (a.ports w).2.2

structure Valid (n d C : ℕ) : Prop where
  hm : 0 < m
  single : ∀ (i : Input I x y) (j : Input I y k) (o : Input I x k),
    PowerDigits.single a.layout a.X a.key a.slotCode a.rightCode a.outputCode i j o =
      (tower m).D.embed (((m^a.exponent:ℕ):ℤ)*(Target I x y k).coeff i j o)
  covers : Covered a.X a.bands
  last : ∀ b ∈ a.bands, b.hi ≤ a.X.length
  pad : a.layout.slots.size ≤ a.layout.orig.size*a.D
  fits : a.layout.orig.size ≤ I*(x*y)
  growth : (a.D:ℝ) ≤ Real.exp ((C:ℝ)*Φ n)
  positive : 1 ≤ a.D
  grades : ∀ b ∈ a.bands, GradeLaw n d C b a.layout.slots.entries
  fan : a.P ≤ n^C
  steps : a.X.length ≤ n^C
  weight : budget a.bands*Population.ell n ≤ C*n
  size : (a.r:ℝ) ≤ area I x y * factor C d
  work : ((I*(y*k)+Sparse.vectorCost a.rightSlots a.Q a.Y.length:ℕ):ℝ) +
    ((a.r+Sparse.vectorCost a.outputSlots a.B a.Z.length:ℕ):ℝ) ≤ area I x y * factor C d
  X : ∀ f ∈ a.X, EdgeBits m (bitCap n C) f
  Y : ∀ f ∈ a.Y, EdgeBits m (bitCap n C) f
  Z : ∀ f ∈ a.Z, EdgeBits m (bitCap n C) f
  scale : a.exponent ≤ bitCap n C

theorem powered (h : a.Valid n d C) (t : ℕ) (i : Input (I^t) (x^t) (y^t))
    (j : Input (I^t) (y^t) (k^t)) (o : Input (I^t) (x^t) (k^t)) :
    PowerDigits.many a.layout a.X a.key a.slotCode a.rightCode a.outputCode t i j o =
    (tower m).D.embed (((m^(a.exponent*t):ℕ):ℤ) *
      (Target (I^t) (x^t) (y^t) (k^t)).coeff i j o) := by
  rw [pow_mul,Nat.cast_pow (m^_)]
  exact PowerDigits.identity _ _ _ _ _ _ _ (tower m).D.embed_one (tower m).D.mul _
    h.single t i j o

end Data
end ThinMatmul.BudgetTransfer.Flat
