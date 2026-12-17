import TiltFactoryColumn

/-! Charge every active gate table at the same depth, tilt, aspect,
and modulus as the direct exporter. A slot bound is reused on the
whole chronological chain, including its passive factors. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Tilt
open SmoothOrders SingleRun ShortListScale Cascade.Compile
open IntegralAlgebra RunLoans LiveCap.Inventory
variable {n L t C D N q s I x y k m d M : ℕ}
  {hn : 513 ≤ n} {j : Fin (n+1)} {z : Adaptive}

def generationLimit (L D N : ℕ) :=
  placementsLimit L D N + transformsLimit L D N + pathLimit N + Meter.pathCap N

theorem generation_poly (L D : ℕ) : Poly (generationLimit L D) :=
  (((placements_poly L D).add (transforms_poly L D)).add pathLimit_poly).add Meter.pathCap_poly

section
variable {plain : Bool} (b : Packed L (Adaptive.traces hn d z) plain)
  {w : needed n (Adaptive.traces hn d z).lists → ℕ} {p : ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n (Adaptive.traces hn d z).lists) p m w)

def generation (N : ℕ) :=
  placements b R N + transformCost b R +
    ((logPath R.1 hn z b.path.built.path).map Slip.fee).sum +
    ((Meter.path R.1 hn z b.path.built.path).map Prod.snd).sum

theorem generation_le (good : LiveCap.Timed z b.path.built.path)
    (sm : m ≤ 2^commonBits n) (guard : 2^(n*d) ≤ 8*N)
    (order : ColumnX.total n (paddedAt w) (Adaptive.traces hn d z).lists ≤ 11620*(n*d))
    (sz : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N)) :
    generation b R N ≤ generationLimit L D N :=
  Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (placements_le b R good sm guard sz)
      (transformCost_le b R guard sm order sz))
    (path_charge b good R.1 guard)) (Meter.path_total R.1 b good guard)

end

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t)
  (M : ℕ) (hm : M^2 ≤ n) (d : ℕ) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (p : WideList.Parameters n (Φ n) q s d)
  (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
  (guard : 2^(n*q) ≤ 8*N)

def generateCharge (N : ℕ) (i : choices n) :=
  let job := h.job j.val j.property M hm d hd hu
  generation (plan hl hd hu job) (code (j:=j.val) (hn:=h.large) (M:=M) hd hu i) N

noncomputable def transport :=
  let job := h.job j.val j.property M hm d hd hu
  traffic (plan hl hd hu job)

include p deg guard in
theorem generated_le (i : choices n) :
    h.generateCharge hl j M hm d hd hu N i ≤ generationLimit L D N ∧
      h.transport hl j M hm d hd hu ≤ transportLimit L D N := by
  let job := h.job j.val j.property M hm d hd hu
  let b := plan hl hd hu job
  let R := code (j:=j.val) (hn:=h.large) (M:=M) hd hu i
  have sz : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N) :=
    (slots hl hd hu job i (kits hl hd hu job i)).symm.trans_le
      (h.bounds hl j M hm d hd hu p deg guard i).1.s
  have orders := order_code (trace h.large d j.val M) h.large
    ((choice j.val M).hm n) b.path.built.hd hu
  exact ⟨generation_le b R (timed hl hd hu job) (orders.2.1 i) (depth_guard p guard)
    ((Nat.le_add_right _ _).trans (orders.2.2.1 i)) sz,
    traffic_le b R (guarded_power p guard).2.2 sz⟩

end Paid

def ledgerLimit (L D N : ℕ) :=
  pageLimit (scaleCost L) D N + ((8*N)^26+3) * (generationLimit L D N + transportLimit L D N)

theorem ledger_poly (L D : ℕ) : Poly (ledgerLimit L D) :=
  (pageLimit_poly (scaleCost L) D).add
    (((((Poly.constant 8).mul Poly.linear).power 26).add (Poly.constant 3)).mul
      ((generation_poly L D).add (transportLimit_poly L D)))

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t)
  (M : ℕ) (hm : M^2 ≤ n) (d : ℕ) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (p : WideList.Parameters n (Φ n) q s d)
  (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
  (guard : 2^(n*q) ≤ 8*N)

noncomputable def records :=
  (h.page hl j M hm d hd hu p deg guard).1.2 +
    ((primes n).entries.map fun i =>
      h.generateCharge hl j M hm d hd hu N i + h.transport hl j M hm d hd hu).sum

theorem records_le : h.records hl j M hm d hd hu p deg guard ≤ ledgerLimit L D N := by
  have count := prime_count (guarded_power p guard).2.2
  refine Nat.add_le_add (h.page hl j M hm d hd hu p deg guard).2.2 ?_
  refine (sum_bounded (primes n).entries _ (fun i _ => ?_)).trans (Nat.mul_le_mul_right _ count)
  obtain ⟨a,b⟩ := h.generated_le hl j M hm d hd hu p deg guard i
  exact Nat.add_le_add a b

end Paid
end ThinMatmul.BudgetTransfer.Flat.Tilt
