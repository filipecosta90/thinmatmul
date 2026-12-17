import PackedRows
import LowerArea
import RootProgram

/-!
# Starting coordinates for the realized three-run trace

All original roots have the same first leg. The independent copies and
the two incident dots form a common register array. We place the true
input entries there in schedule order and give the other registers
zero initial value.
-/
namespace ThinMatmul.BudgetTransfer.Packed
open SingleRun (Three)
open RunLoans (final)
open IntegralAlgebra (extension)
open IntegralAlgebra.Prepared (cap)
open IntegralAlgebra.Initial (Place countSlots)
open StoppedList (Input)
open GroupedRect.Combine (blocks blocks_nd)
open WindowPower
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d L m : ℕ} {a : Three n d μ} (p : Packed L a plain)

def roots : PackedBranch.Shapes (2*d) := fun _ => MultiState.rootX p.path.y p.path.u

theorem root_output (i : Fin (2*d)) : (p.roots i).output = .x := rfl

theorem root_x (i : Fin (2*d)) : (p.roots i).x ≤ cap n := by
  change p.path.y+p.path.u+1 ≤ cap n
  rw [p.path.size]
  exact Nat.le_add_right _ _

theorem root_y (i : Fin (2*d)) : (p.roots i).y ≤ cap n :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 1) (p.root_x i)

theorem root_z (i : Fin (2*d)) : (p.roots i).z ≤ cap n :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 1) (p.root_x i)

include p in
theorem space_lower :
    actualCopies L a * (final L a 1 * final L a 2) ≤ space L n d := by
  rw [← Nat.mul_assoc]
  exact p.lower_pad (Nat.le_add_right _ _)

theorem space_eq (L n d : ℕ) :
    space L n d = SingleRun.Spare.start L n d * 2^(2*L*d) * countSlots n d := by
  unfold space RunLoans.paddedSlots countSlots IntegralAlgebra.Initial.radius
    IntegralAlgebra.Initial.reserve
  ac_rfl

private def rowLayout {J : Type} [DecidableEq J] {u v : ℕ} (s : Schedule J)
    (nd : s.entries.Nodup) (fits : s.size ≤ u*v) :
    Unpadded.Layout J (Fin u × Fin v) :=
  let e : Fin u × Fin v ≃ Fin (u*v) := finProdFinEquiv
  let z := Layer.Layout.ofSchedule s fits
  { orig := s
    slots := IntegralAlgebra.Parallel.copies u (Schedule.fin v)
    unique := nd
    distinct := IntegralAlgebra.Parallel.distinct _ (Schedule.fin v) (List.nodup_finRange _)
    place := fun i => e.symm (z.put i)
    atSlot := fun j => z.get (e j)
    exact_slot := fun j i => by
      constructor
      · intro h
        exact (congrArg e.symm (z.inv _ _ h)).trans (e.symm_apply_apply j)
      · intro h
        rw [← h,e.apply_symm_apply,z.read] }

/-- The true input schedule and its injection into the matrix array. -/
def layout :
    Unpadded.Layout (Input (actualCopies L a) (final L a 1) (final L a 2))
      (Fin (SingleRun.Spare.start L n d * 2^(2*L*d)) × Place n d) :=
  rowLayout (blocks _ _ _) blocks_nd (by
    rw [← space_eq]
    simpa only [blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size] using
      p.space_lower)

theorem layout_inputs : p.layout.orig =
    blocks (actualCopies L a) (final L a 1) (final L a 2) := rfl

theorem layout_orig : p.layout.orig.size = actualCopies L a * (final L a 1 * final L a 2) := by
  change (blocks (actualCopies L a) (final L a 1) (final L a 2)).size = _
  simp [blocks]

theorem layout_rows :
    p.layout.slots = IntegralAlgebra.Parallel.copies (SingleRun.Spare.start L n d * 2^(2*L*d)) (Schedule.fin (countSlots n d)) := rfl

theorem layout_slots : p.layout.slots.size = space L n d := by
  rw [layout_rows,space_eq,IntegralAlgebra.Parallel.copies,Schedule.size_pair,Schedule.size_fin,Schedule.size_fin]

theorem layout_start (hm : 0 < m) (i : Input (actualCopies L a) (final L a 1) (final L a 2)) :
    (extension hm).h.map ∘ PowerDigits.start p.layout some i =
      MultiTensor.delta (p.layout.place i) := by
  funext s
  by_cases h : p.layout.place i = s
  · simp only [Function.comp_apply,PowerDigits.start,(p.layout.exact_slot _ _).mpr h,
      MultiTensor.delta,ite_eq_left h,Option.bind_some,Option.map_some,
      Option.getD_some,ite_true,(extension hm).h.one]
  · have miss : p.layout.atSlot s ≠ some i := fun e => h ((p.layout.exact_slot _ _).mp e)
    rw [Function.comp_apply,PowerDigits.start,MultiTensor.delta,ite_eq_right h]
    cases e : p.layout.atSlot s with
    | none => exact (extension hm).h.zero
    | some j =>
        have ne : i ≠ j := by rintro rfl; exact miss e
        simp only [Option.bind_some,Option.map_some,Option.getD_some,ite_eq_right ne,
          (extension hm).h.zero]

end
end ThinMatmul.BudgetTransfer.Packed
