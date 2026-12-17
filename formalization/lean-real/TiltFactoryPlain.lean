import TiltFactoryPlainRows

/-! The zero-tilt reader is priced at exactly the selected depth.
Both readers use the same bound, independent of the query, tilt,
scale and aspect. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6900
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Paid
open ShortListScale SmoothOrders Cascade.Compile SingleRun IntegerChoice
open private page_small viewOf from WindowReceipt
variable {n N t L D : ℕ}
  (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t)
  (a : PageIndex n N)
  (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))

def plainWork (i : choices n) :=
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let g := h.job j.val j.property _ hd hu
  let b := plan hl hd hu g
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  Tilt.generation b R N + Tilt.trafficRun b

include deg in
theorem plainWork_le (i : choices n) :
    h.plainWork hl j a i ≤ Tilt.generationLimit L D N + transportLimit L D N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let g := h.job j.val j.property _ hd hu
  let b := plan hl hd hu g
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  have sz : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N) :=
    (page_small h hl deg j a i (h.kits hl j a i)).s
  have ord := order_code (script h.large (depth a) j.val) h.large (by simp) b.path.built.hd hu
  have low := (Sweep.room h.large hd (page_budget h.large a)).1
  exact Nat.add_le_add (Tilt.generation_le b R (route_timed hl hd hu g)
    (ord.2.1 i) (page_budget h.large a)
    ((Nat.le_add_right _ _).trans (ord.2.2.1 i)) sz) ((Tilt.trafficRun_eq b).trans_le (Tilt.traffic_le b R low sz))

def plainBilled :
    {r : Entry n × ℕ // r.1 = h.plainAt hl j (depthIndex a) ∧
      r.2 ≤ Tilt.ledgerLimit L D N} := by
  let z := h.plainPage hl deg j a
  let extra := ((primes n).entries.map (h.plainWork hl j a)).sum
  have low := (Sweep.room h.large (depthIndex a).property (page_budget h.large a)).1
  exact ⟨(z.val.1,z.val.2+extra),z.property.1,Nat.add_le_add z.property.2
    ((sum_bounded (primes n).entries _ (fun i _ => h.plainWork_le hl j a deg i)).trans
      (Nat.mul_le_mul_right _ (Tilt.prime_count low)))⟩

def plainMeasured (q : ℕ) (hq : Φ n ≤ q)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (guard : 2^(n*q) ≤ 8*N) :
    {r : Entry n × ℕ // r.1 = h.plainAt hl j (Book.select h.large q hq) ∧
      r.2 ≤ Tilt.ledgerLimit L D N} := by
  have budget : n*q ≤ (8*N).log2 :=
    (Nat.le_log2 ((Nat.two_pow_pos _).trans_le guard).ne').mpr guard
  let u := h.plainBilled hl j (selected h.large q hq budget) deg
  exact ⟨u.val,u.property.1.trans (congrArg (h.plainAt hl j)
    (index_selected h.large hq budget)),u.property.2⟩

end ThinMatmul.BudgetTransfer.Flat.Paid
