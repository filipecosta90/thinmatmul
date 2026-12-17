import StraightRoots

/-! The mixed Fourier layer uses a single common order. -/
namespace ThinMatmul.Aspect.Scale
open IntegralAlgebra SmoothOrders PackedFourier ChainRows
open IntegralAlgebra.RootSteps (Slot load bound view select_load port wire wire_port slots slots_size ys zs pickY pickZ)
open IntegralAlgebra.BodyColumns (inv power power_raw power_bits inv_bits)
open IntegralAlgebra.BodyColumns.Action (Entry)
open IntegralLayers (Factor Coeff raw cleared exponent)
open MultiState (Config Shape Leg)
open Interpolate (prod)
open Panel (total total_congr)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m C s n H p d Q B : ℕ} {hm : 0 < m} {T : Type} {gs : SingleRun.Lists} {w : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m w)

def cell (a : Shape) (leg : Leg) (j k : Fin (capacity n)) : Entry R.1 1 :=
  if _ : j.val < (root R).n then
    if leg = a.output then
      if h : k.val < (root R).n then
        (BodyColumns.inv R.1 (root R).n).times
          (power R.1 (parts R) ((Fourier.J (⟨k.val,h⟩ : Fin (root R).n)).val*j.val))
      else Coeff.integral _ _ _ 0
    else (power R.1 (parts R) (j.val*k.val)).raise (by decide)
  else Coeff.integral _ _ _ 0

theorem cell_bits (bits : m ≤ 2^B) (a : Shape) (leg : Leg) (j k : Fin (capacity n)) :
    Height (orders m) (cell R a leg j k).cleared (2^B) := by
  unfold cell
  split
  · split
    · split
      · exact (inv_bits R.1 _ _ _).weaken bits
      · simp only [Coeff.integral,Lean.Grind.Semiring.mul_zero]
        exact Height.zero _ _
    · simp only [Coeff.raise, Nat.sub_zero,Lean.Grind.Semiring.pow_one]
      exact ((power_bits R.1 _ _).natural m).weaken (by simpa using bits)
  · simp only [Coeff.integral,Lean.Grind.Semiring.mul_zero]
    exact Height.zero _ _

theorem cell_eq (a : Shape) (leg : Leg) (j k : Fin (capacity n)) :
    (cell R a leg j k).raw = (root R).weight a leg k.val j.val := by
  have rt : (root R).root = Fourier.root ((parts R).map (digit R.1)) := rfl
  have iv : (root R).inv = (BodyColumns.inv R.1 (root R).n).raw := rfl
  unfold cell Transform.weight
  split
  · split
    · unfold backward
      split
      · rw [Fourier.entry,rt,iv]
        exact congrArg (_ * ·) (power_raw R.1 (parts R) _)
      · exact (extension R.1).h.zero
    · rw [forward,rt]
      exact power_raw R.1 (parts R) _
  · exact (extension R.1).h.zero

variable (G : Config s) (leg : Leg)
def rows : RootCells R.1 s (capacity n) := fun i => cell R (G.factors i) leg

theorem rows_eq (pos : 0 < capacity n) (x : Fin s → ℕ) (j : Fin s → Fin (capacity n))
    (fit : ∀ i, x i < capacity n) :
    prod (fun i => (rows R G leg i (j i) (bound pos x i)).raw) =
      PackedFourier.linear G (fun _ => root R) leg x (view j) := by
  apply congrArg prod
  funext i
  rw [rows,cell_eq]
  exact congrArg (fun y => (root R).weight (G.factors i) leg y (view j i))
    (congrFun (RootSteps.view_bound pos x fit) i)

theorem capacity_pos (n : ℕ) : 0 < capacity n := Nat.add_pos_left (Nat.two_pow_pos _) _
theorem initial_size (fit : ∀ i, (G.factors i).need ≤ (root R).n) :
    (slots G (capacity n)).size = (initial G (fun _ => root R) fit).terms :=
  (slots_size G _).trans (initial_terms G _ fit).symm
end
end ThinMatmul.Aspect.Scale
