import TiltFactoryReceipt

/-! For a page admitted by the length guard, all modulus choices,
including the full physical records, have a common size bound. -/
set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 1700000
set_option cleanup.letToHave false

namespace ThinMatmul.BudgetTransfer.Flat.Tilt.Paid
open SingleRun RunLoans ShortListScale SmoothOrders Writing
variable {n t L q s N D : ℕ}
  (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t)
  (M : ℕ) (hm : M^2 ≤ n) (d : ℕ) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (p : WideList.Parameters n (Φ n) q s d)
  (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
  (guard : 2^(n*q) ≤ N)

def view (i : choices n) :=
  let g := h.job j.val j.property M hm d hd hu
  physical hl hd hu g i (kits hl hd hu g i)

theorem view_eq (i : choices n) :
    let r := h.view hl j M hm d hd hu i
    let c := (h.entry hl j M hm d hd hu).1.cell i
    c = ⟨(header h.large d L j.val M).modulus i,r.extract⟩ := by
  let g := h.job j.val j.property M hm d hd hu
  let f := fun i => (emit hl hd hu g i hm (kits hl hd hu g i)).val
  let a := header h.large d L j.val M
  have cell : (a.fill f).cell = fun i => ⟨a.modulus i,f i⟩ :=
    get_record (primes n) (fun i => (⟨a.modulus i,f i⟩ : Σ m, Data a.I a.x a.y a.k m))
  change (a.fill f).cell i = ⟨a.modulus i,(h.view hl j M hm d hd hu i).extract⟩
  rw [cell]
  exact congrArg (fun u => (⟨a.modulus i,u⟩ : Σ m, Data a.I a.x a.y a.k m))
    (physical_eq hl hd hu g i hm (kits hl hd hu g i)).symm

include p deg guard in
theorem bounds (i : choices n) :
    let v := h.view hl j M hm d hd hu i
    v.Small (viewBase (scaleCost L) D N) ∧ Ready v.extract (viewBase (scaleCost L) D N) :=
  physical_bounds hl hd hu _ i hm _ p deg guard

include p deg guard in
theorem entry_ready (i : choices n) :
    Ready (((h.entry hl j M hm d hd hu).1.cell i).2) (viewBase (scaleCost L) D N) := by
  rw [h.view_eq hl j M hm d hd hu i]
  exact (h.bounds hl j M hm d hd hu p deg guard i).2

include p deg guard in
theorem entry_file (i : choices n) :
    let a := ((h.entry hl j M hm d hd hu).1.cell i).2
    let B := viewBase (scaleCost L) D N
    a.Writable B ∧ (a.bytes B).length ≤ Writing.limit B :=
  let ready := h.entry_ready hl j M hm d hd hu p deg guard i
  ⟨writable ready,written ready⟩

end ThinMatmul.BudgetTransfer.Flat.Tilt.Paid
