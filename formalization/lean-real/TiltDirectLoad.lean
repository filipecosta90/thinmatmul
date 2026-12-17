import TiltDirectLive
import VectorPrefix

/-! Read the stored X load map once per requested port. The extra zero register
keeps vacant ports independent of the input schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5900

namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralLayers IntegralAlgebra IntegralList
open GroupedCopies WindowPower StoppedList
open PowerDigits (wire block tensor)
variable {I x y k m n q t d C M : ℕ} (a : Data I x y k m)

open GroupedRect GroupedRect.Combine
open Transpose ScanCircuit FiniteFormula
open RawPort RawPort.Vector
open BoundedBank (Allowed)
open PowerDigits (wire block)
variable {ok : E m → Prop} {Z u v : ℕ}
set_option cleanup.letToHave false

def seedBill (Z : ℕ) := cap ((Z+1)*16+((Z+1)*128+1)) + ((Z+1)*16+((Z+1)*128+1))

def single_program (allowed : ∀ f ∈ a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (pad : a.layout.slots.size ≤ a.layout.orig.size*a.D) (s : Fits I x y k)
    (small : a.s ≤ Z) (pos : 0 < a.s) :
    Program (a.single_left allowed pad).1 (seedBill Z) := by
  let L := blocks I x y
  let A := Addressed.Safe.start ok L blocks_nd
  let f := Unpadded.prefixNet a.layout a.X
  let load (X : GroupedRect.Combine.Block I x y → E m) (j : Fin a.j) := ((a.key j).map X).getD 0
  let seen : ∀ j, A.Has (fun X => load X j) := by
    intro j
    unfold load
    cases a.key j with
    | none => exact A.nil
    | some i => exact Addressed.Safe.initial ok L blocks_nd i
  have safe : Allowed ok f.gates := Layer.Sparse.allowed ok a.layout.slots false _ allowed
  let base := (beginBank ok L blocks_nd).widen (show 1 ≤ (Z+1)*16 by omega)
  let code : RawCode f ((Z+1)*128) := by
    have h := a.prefixCode a.X.length small pos
    rw [List.take_length] at h
    exact h
  let reads : ∀ j, RawPort.Read (seen j).val ((Z+1)*16) := by
    intro j
    let r : A.O := match a.keys.read j with
      | none => Sum.inr ()
      | some i => Sum.inl i
    refine ⟨(r,(j.val+1)*16),?_,?_⟩
    · unfold r seen load key
      generalize a.keys.read j = w
      cases w <;> rfl
    · exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (j.isLt.le.trans (a.orig_le_slots.trans small)))
  let q := RawPort.call A f load seen safe base code reads
  let b := A.call f load seen safe
  let Y (X : GroupedRect.Combine.Block I x y → E m) (i : Fin a.s) := f.eval (load X) i
  let out := finishBank b.dest (Schedule.fin _) (List.nodup_finRange _) Y b.result q.1.state q.2
  have large : 100 ≤ seedBill Z := by unfold seedBill;omega
  exact ⟨out,(Written.three I x y s.copies
    (s.nonempty.trans_le (le_min_iff.mp s.fits).1)
    (s.nonempty.trans_le (le_min_iff.mp s.fits).2)).widen (by omega),
    (Written.ord a.s pos).widen (by omega)⟩

end ThinMatmul.BudgetTransfer.Flat.Data
