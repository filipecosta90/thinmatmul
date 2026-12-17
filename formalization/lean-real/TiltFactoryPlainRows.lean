import TiltFactoryPlainIdentity

/-! The retained ordinary page. Tabulate a bank once, using the same
integer pricing pass as the tilted exporter. Charge writing its file
with dormant intervals normalized, retaining the original masks for
the exact in-memory input to the reader. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Paid
open ShortListScale SmoothOrders Writing Cascade.Compile
open Sweep.Trial
open private pair pair_eq from TiltFactoryCharge
variable {n N t L D : ℕ}
  (h : Paid n t L) (hl : 184921 ≤ L)
  (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
  (j : Aspect n t) (a : PageIndex n N)

def plainCell (i : choices n) :
    let b := metadata h.large (depth a) L j.val
    {r : (Σ m, Data b.I b.x b.y b.k m) × ℕ //
      r.1 = ⟨b.modulus i,(h.item hl j (depthIndex a) i).val.compact⟩ ∧
      r.2 ≤ Tilt.recordFee (scaleCost L) D N} := by
  let f := forPrime (L:=L) h.large a j.val i
  let u := h.kits hl j a i
  let w := h.receipt hl deg j a i u
  let B := viewBase (scaleCost L) D (8*N)
  let z := w.val.1.val.trim
  let fee := w.val.2 + 4*z.tests.length + (z.bytes B).length
  have small : Ready z B := by
    unfold z
    rw [w.property.1]
    exact h.storage hl deg j a i u
  have cap : fee ≤ fullLimit (scaleCost L) D (8*N) :=
    Nat.add_le_add (Nat.add_le_add w.property.2 (Nat.mul_le_mul_left 4 small.tests))
      (written small)
  refine ⟨(pair f.out.1 f.ok w.val.1.val,f.out.2+fee+(radius N+32)),?_,
    Nat.add_le_add_right (Nat.add_le_add f.paid cap) _⟩
  dsimp only
  rw [pair_eq,w.property.1]
  unfold item
  rw [compact_emit]
  rfl

def plainAt (d : DepthIndex n) :=
  (metadata h.large d.val.val L j.val).fill (fun i => (h.item hl j d i).val.compact)

def plainPage :
    {r : Entry n × ℕ // r.1 = h.plainAt hl j (depthIndex a) ∧
      r.2 ≤ Tilt.pageLimit (scaleCost L) D N} := by
  let b := metadata h.large (depth a) L j.val
  let rows := h.plainCell hl deg j a
  let z := Sweep.enumerate (primes n) (fun i => (rows i).val)
  let e : Entry n := ⟨b.I,b.x,b.y,b.k,z.1⟩
  refine ⟨(e,z.2),?_,?_⟩
  · refine congrArg (Entry.mk b.I b.x b.y b.k) ?_
    rw [show z = _ from Sweep.enumerate_eq (primes n) (fun i => (rows i).val)]
    exact congrArg (record (primes n)) (funext fun i => (rows i).property.1)
  · have low := (Sweep.room h.large (depthIndex a).property (page_budget h.large a)).1
    dsimp only [z]
    rw [Sweep.enumerate_eq]
    exact (sum_bounded (primes n).entries _ (fun i _ => (rows i).property.2)).trans
      (Nat.mul_le_mul_right _ (Tilt.prime_count low))

end ThinMatmul.BudgetTransfer.Flat.Paid
