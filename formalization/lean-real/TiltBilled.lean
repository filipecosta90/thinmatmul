import TiltInvoice
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 5800
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun IntegralPlain
variable {n q M C L d t u v : ℕ} {A ρ : ℝ}

theorem unit_interval (j : Aspect n t) (hn : 513 ≤ n) :
    0 ≤ Grid.point n j.val ∧ Grid.point n j.val ≤ 1 := by
  unfold Grid.point
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega))).mpr
  rw [one_mul]
  exact Nat.cast_le.mpr (Nat.le_of_lt_succ j.val.isLt)

theorem Tilt.Paid.visits (h : Tilt.Paid n t L) (hl : 184921 ≤ L)
    (j : Aspect n t) (hp : 1 ≤ M) (hm : M^2 ≤ n) :
    Cascade.Compile.Guarded.First.Issued (h.lookup hl j hp hm) := by
  refine invoiceTilt _ ?_
  intro q hq
  let p := parameters h.large hq
  let E := h.entry hl j M hm _ p.shapes.1 p.shapes.2.1
  unfold Tilt.Paid.lookup
  exact certifiedTilt E.val E.property h.large hm hp (by omega)
    (unit_interval j h.large).1 (unit_interval j h.large).2 p
    (A:=Tilt.cost L) (le_max_right ..) (le_max_left ..)

theorem Paid.writes_plain (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t) :
    Cascade.Compile.Writes (h.plainReader hl j) := by
  refine invoiceOrdinary _ ?_
  intro q hq
  let D := Book.select h.large q hq
  let a := metadata h.large D.val.val L j.val
  let g := fun i => (h.item hl j D i).val.compact
  have ok : (a.fill g).Valid D.val.val (scaleCost L) L (Grid.point n j.val) :=
    Header.filled _ ((h.ready hl).choose_spec.2.2 j.val j.property _ D.property
      (Nat.le_of_lt_succ D.val.isLt)).1 _ (fun i => Data.compact_valid _ (h.item hl j D i).property)
  unfold Paid.plainReader
  exact certifiedOrdinary (a.fill g) ok h.large h.time (by omega)
    (unit_interval j h.large).1 (unit_interval j h.large).2 (parameters h.large hq)

end ThinMatmul.BudgetTransfer.Flat
