import SeedTemplate
import RootLeft
import GroupLoaders

/-! Addresses of both vector outputs are read from the concrete
rank-wire list. This bypasses the existential selection of parallel copies. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra IntegralAlgebra.Initial SmoothOrders SingleRun WindowPower
open IntegralAlgebra.Prepared (startConfig matrixWires RootSlot cap cap_pos)
open StoppedList (Input)
open GroupedRect.Combine (blocks blocks_nd)
open RunLoans (final)
variable {μ n d L m p : ℕ} {a : Three n d μ} {plain : Bool}
namespace Ports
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


abbrev Layout (L : ℕ) (a : Three n d μ) :=
  Unpadded.Layout (Input (actualCopies L a) (final L a 1) (final L a 2)) (MatrixSlot L n d)

def distribute (b : Packed L a plain) (x y : ℕ) (hx : x = final L a 1)
    (hy : y = final L a 2) : Layout L a :=
  let f : Unpadded.Layout (Input (actualCopies L a) x y) (MatrixSlot L n d) :=
    rowLayout (blocks _ _ _) blocks_nd (by
      rw [hx,hy]
      unfold stars
      rw [← Packed.space_eq]
      simpa only [blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size] using
        b.space_lower)
  cast (by rw [hx,hy]) f

def inputs (b : Packed L a plain) : Layout L a :=
  distribute b _ _ (side_eq L a 1) (side_eq L a 2)

theorem inputs_eq (b : Packed L a plain) : inputs b = b.layout := by
  have eq (x y : ℕ) (hx : x = final L a 1) (hy : y = final L a 2) :
      distribute b x y hx hy = b.layout := by
    subst x y
    rfl
  exact eq _ _ _ _

def vector (L n : ℕ) (F : PackedBranch.Shapes (2*d))
    (j : Fin (matrixWires L n F).length) : Fin (Spare.reserved n d) × RootSlot L n F :=
  let z := (matrixWires L n F).get j
  (z.1,RootSteps.port (startConfig L n F) (cap_pos n) z.2)

theorem vector_eq (b : Packed L a plain) {w : needed n a.lists → ℕ}
    (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
    (choice : PackedBranch.Group.Reader (K R.1))
    (j : Fin (b.formula R choice).terms) :
    vector L n b.roots j =
      b.path.built.vectorPort R b.paid b.path.matchJobs b.big choice j := by
  let g := b.path.built
  let r := g.active_rank R b.paid b.path.matchJobs choice
  let e := PackedFourier.repeated_all r (g.restored b.big) j
  have h := PackedFourier.repeated_get r (g.restored b.big) e.choose e.choose_spec.choose
  rw [← e.choose_spec.choose_spec] at h
  change (matrixWires L n b.roots).get j = _ at h
  unfold vector
  rw [h]
  rfl

end Ports
end ThinMatmul.BudgetTransfer.Flat
