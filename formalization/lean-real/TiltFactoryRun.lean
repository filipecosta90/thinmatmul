import TiltFactoryLedger
import TiltFactoryTravel

/-! Executable invoice for the entries in the wide reader. The arithmetic
on ledger counters is performed on integers throughout. No site or shape
is chosen from its certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7100
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Tilt
open SmoothOrders SingleRun ShortListScale Cascade.Compile
open ChainRows.Prefix.HistoryCost.WireCost (Transport.headers Transport.run Transport.initial
  Transport.initial_ok Transport.run_eq Pool.totalCharge)
variable {n L t D N d M q : ℕ} {hn : 513 ≤ n} {z : Adaptive}

def trafficRun {plain : Bool} (b : Packed L (Adaptive.traces hn d z) plain) :=
  let v := Transport.run b.path.built.path (Transport.initial L n d).value
  let k := (Ports.inputs b).slots.size
  5*(k*v.1)+k*v.2+Pool.totalCharge b+(Transport.headers L n d b.path.built.path).bits

theorem trafficRun_eq {plain : Bool} (b : Packed L (Adaptive.traces hn d z) plain) :
    trafficRun b = traffic b := by
  unfold trafficRun traffic wirePrice lanePrice carryPrice
  rw [Transport.initial_ok,Transport.run_eq,Ports.inputs_eq]
  rfl

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t)
  (M : ℕ) (hm : M^2 ≤ n) (q : ℕ) (hq : Φ n ≤ q)
  (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
  (guard : 2^(n*q) ≤ 8*N)

def measured :
    let p := parameters h.large hq
    {r : Entry n × ℕ //
      r.1 = (h.entry hl j M hm _ p.shapes.1 p.shapes.2.1).val ∧
      r.2 ≤ ledgerLimit L D N} := by
  let p := parameters h.large hq
  let hd := p.shapes.1
  let hu := p.shapes.2.1
  let r := h.page hl j M hm _ hd hu p deg guard
  let b := plan hl hd hu (h.job j.val j.property M hm _ hd hu)
  let fee := trafficRun b
  let extra := ((primes n).entries.map fun i =>
    h.generateCharge hl j M hm _ hd hu N i + fee).sum
  refine ⟨(r.val.1,r.val.2+extra),r.property.1,?_⟩
  change r.val.2+extra ≤ _
  dsimp only [extra,fee]
  rw [trafficRun_eq]
  exact h.records_le hl j M hm _ hd hu p deg guard

end Paid
end ThinMatmul.BudgetTransfer.Flat.Tilt
