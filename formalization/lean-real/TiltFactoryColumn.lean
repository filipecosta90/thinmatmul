import TiltFactoryRoute

/-! Charge the initial transform and the mixed-radix columns on the
exact lists selected by the tilted policy. -/
set_option autoImplicit false
set_option maxRecDepth 6900
set_option maxHeartbeats 1700000
set_option cleanup.letToHave false

namespace ThinMatmul.BudgetTransfer.Flat.Tilt
open SmoothOrders ShortListScale IntegralAlgebra
open IntegralAlgebra.Initial.Replay
open IntegralAlgebra.Modular.Expr.Select
open Cascade.Compile (Poly)
variable {n d L μ p m N D : ℕ} {a : SingleRun.Three n d μ} {plain : Bool}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)

def transformsLimit (L D N : ℕ) := initialLimit L D N + xLimit L D N +
  columnLimit L D N + shortLimit L D N + crtLimit L D N

theorem transforms_poly (L D : ℕ) : Poly (transformsLimit L D) :=
  ((((initialLimit_poly L D).add (xLimit_poly L D)).add (columnLimit_poly L D)).add
    (shortLimit_poly L D)).add (crtLimit_poly L D)

def transformCost :=
  let rows := (Ports.inputs b).slots
  let f := paddedAt w
  rows.total (fun z => (GradeMeter.initial R z.2.val d).fee) +
    rows.size * Numeric.frameBill R.1 (Initial.pos_order R) (Initial.fit_order R).2.2 n d +
    GradeMeter.columnWork n d rows.size f a.lists +
    Numeric.allColumns m n d rows.size f a.lists +
    a.lists.length * Numeric.prepPrice m d rows.size

theorem transformCost_le
    (guard : 2^(n*d) ≤ 8*N)
    (sm : m ≤ 2^commonBits n)
    (order : ColumnX.total n (paddedAt w) a.lists ≤ 11620*(n*d))
    (sz : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N)) :
    transformCost b R ≤ transformsLimit L D N := by
  have hn := b.path.built.hn
  have hd : Φ n ≤ d := by simpa only [Φ,BlockVariance.sigma,Nat.mul_assoc] using b.path.built.hd
  have hu := b.path.built.hu
  obtain ⟨nn,mm⟩ := Sweep.room hn hd guard
  have dn : d ≤ 8*N := (Nat.le_mul_of_pos_left _ (show 0 < n by omega)).trans
    (Nat.lt_two_pow_self.le.trans guard)
  have small : Initial.countSlots n d ≤ viewBase (scaleCost L) D (8*N) := by
    have p : 0 < SingleRun.Spare.start L n d := Nat.add_pos_left (Nat.two_pow_pos _) _
    apply le_trans _ sz
    erw [Ports.inputs_eq,Packed.layout_slots,Packed.space_eq]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos p (Nat.two_pow_pos _))
  have rt := GradeMeter.table R L hn b.path.built.hd hu (Ports.inputs b).slots
  have charge := rt.trans (Nat.mul_le_mul sz (Finset.le_sup (f:=GradeMeter.rootFee)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le nn))))
  have fm := Nat.mul_le_mul sz (Numeric.frameBill_le R hn b.path.built.hd nn dn (sm.trans mm) small)
  have col := GradeMeter.column_bound a (paddedAt w) hn hu order nn sz
  have short := Numeric.columns_bound a (paddedAt w) hn hu order nn sz (sm.trans mm)
  have crt := Numeric.crt_bound a hn hu nn sz (sm.trans mm)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add charge fm) col) short) crt

end ThinMatmul.BudgetTransfer.Flat.Tilt
