import StartRows
import RationalShear

/-! Construct the tensor shear over rational grades, with the
comparison routine at the head of the list for each channel. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Initial.Replay
open Population (ell)
open SmoothOrders (needed lengthAt Reserved reservation)
open SingleRun.Spare (reserved)
open SpareCopies Layer IntegralLayers WindowPower GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d t p H P : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

open PackedFourier.X (bundle)
universe u
variable {F : Type u} [Lean.Grind.CommRing F]

open RationalStop (real lift)
variable {S : Type} {l : List (SpareCopies.Factor F)}

structure Same (x : Layer.Block F S ℝ P) (y : Layer.Block F S ℚ P) : Prop where
  step : x.steps = y.steps
  grade : x.grade = RationalStop.lift y.grade

theorem wire (w : Wire F S S) :
    Same (Wire.block (P:=P) fieldBias w) (Wire.block fieldBias w) :=
  ⟨rfl,by funext; simp [Wire.block,Layer.Block.raw,RationalStop.lift]⟩

def run {l : List (SpareCopies.Factor F)} (h p : ℕ) (r : F) (dir : Bool) (u : Decisions l) (small : ∀ a ∈ l, a.rows.size ≤ P) :
    Full F (cells (h+1) l) ℚ P := by
  match u with
  | .nil => exact Full.unit
  | @Decisions.cons _ _ a l e rest =>
    letI := e
    exact Full.product fieldBias (channel h p r dir a (small a List.mem_cons_self))
      (run h p r dir rest (fun b hb => small b (List.mem_cons_of_mem a hb)))

theorem run_eq (h p : ℕ) (r : F) (dir : Bool) (u : Decisions l) (s : Support l P) :
    Same (Layer.shear fieldBias h p r dir l s).toBlock (run h p r dir u s.size).toBlock := by
  induction u with
  | nil =>
    exact ⟨rfl,by funext; simp [Layer.shear,run,Full.unit,RationalStop.lift]⟩
  | @cons a l e rest ih =>
    have eq : s.eq a List.mem_cons_self = e := Subsingleton.elim ..
    have recd := ih s.tail
    rw [Layer.shear,run]
    erw [eq]
    constructor
    · simp only [Full.product,recd.step]
      rfl
    · funext z
      simp only [Full.product,Full.combined,recd.grade,RationalStop.bit,RationalStop.lift,Rat.cast_add]

end ThinMatmul.IntegralAlgebra.Initial.Replay
