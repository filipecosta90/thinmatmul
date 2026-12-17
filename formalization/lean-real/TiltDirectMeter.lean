import TiltDirectScales

/-! All bounds for one prime. The maximum is taken on the actual
program dimensions, so no external estimate is needed by the meter. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace ThinMatmul.BudgetTransfer.Flat
open RawPort RawPort.Vector Cascade.Compile
variable {I x y k m t u v P V : ℕ}

namespace Data

def extent (a : Data I x y k m) (u v t size : ℕ) :=
  max 2 (max (2304*t) (max (I^t) (max (x^t) (max (y^t) (max (k^t)
    (max u (max v (max (a.s^t) (max (a.r^t) (max a.u (max a.v size)))))))))))

theorem extent_ready (a : Data I x y k m) (u v t size : ℕ) (cp : 7 ≤ I) :
    ReadyDirect a u v t (a.extent u v t size) ∧ size ≤ a.extent u v t size := by
  unfold extent
  constructor
  · constructor <;> first | exact cp | simp only [le_max_iff,le_refl,or_true,true_or]
  · simp only [le_max_iff,le_refl,or_true]

theorem extent_le (a : Data I x y k m) {size : ℕ}
    (h : ReadyDirect a u v t P) (hs : size ≤ P) : a.extent u v t size ≤ P := by
  simp only [extent,max_le_iff]
  exact ⟨h.up,h.time,h.ii,h.xx,h.yy,h.kk,h.uu,h.vv,h.slots,h.rank,h.right,h.decode,hs⟩

theorem firstBill_poly {f : ℕ → ℕ} (h : Poly f) :
    Poly (fun N => firstBill (f N) (f N) (f N) (f N)) := by
  let c := Poly.constant
  let a := h.add (c 1)
  let b := ((h.add h).add (c 4)).power 2
  let digits := ((c 3).mul ((((c 2).add (h.mul b)).add ((c 3).mul b)).add (c 16))).add (c 128)
  let rows := (a.mul (c 16)).add ((a.mul (c 128)).add (c 1))
  let one := ((rows.add (c 64)).power 2).add rows
  let pow := a.mul ((((c 3).mul one).add ((c 6).mul digits)).add (c 512))
  let all := (c 1).add ((h.mul h).mul ((pow.add (c 1)).add (c 1)))
  exact ((all.add (c 64)).power 2).add (all.add (c 1))

def streamLimit (P : ℕ) := portLimit P (firstBill P P P P + 200) (preFee P P)

theorem streamLimit_poly {f : ℕ → ℕ} (h : Poly f) :
    Poly (fun N => streamLimit (f N)) := by
  let c := Poly.constant
  let a := h.add (c 1)
  let b := ((h.add h).add (c 4)).power 2
  let k := (((((a.power 3).add h).add (c 32)).mul (c 128)).add (c 16))
  let d := ((c 3).mul ((((c 2).add (h.mul b)).add ((c 3).mul b)).add (c 16))).add (c 128)
  exact portLimit_poly h ((firstBill_poly h).add (c 200))
    (a.mul ((((c 3).mul k).add ((c 6).mul d)).add (c 512)))

theorem stream_le (pp : P ≤ V) (tt : t ≤ V) (uu : u ≤ V) (vv : v ≤ V) :
    portLimit P (firstBill P t u v + 200) (preFee P t) ≤ streamLimit V := by
  unfold streamLimit portLimit
  have ps : firstBill P t u v ≤ firstBill V V V V := by
    unfold firstBill poweredBill seedBill powerCost digits oneCost unitCost cap
    dsimp only
    gcongr
  have vs : preFee P t ≤ preFee V V := by
    unfold preFee powerCost seedFee digits oneCost unitCost
    gcongr
  gcongr

end Data

def directCap (C D N : ℕ) :=
  let P := directBase C D N
  let w := Data.streamLimit P
  w + w*probeFee P + costLimit P + P + P*scaleLimit C N

theorem directCap_poly (C D : ℕ) : Poly (directCap C D) := by
  let p := directBase_poly C D
  let w := Data.streamLimit_poly p
  exact (((w.add (w.mul (probe_poly p))).add (costLimit_poly p)).add p).add
    (p.mul (scaleLimit_poly C))

end ThinMatmul.BudgetTransfer.Flat
