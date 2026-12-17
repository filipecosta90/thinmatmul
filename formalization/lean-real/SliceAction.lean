import RootSlices
import InitialInterface

/-! Sequential execution of the reserved Fourier programs on the first
leg. Every root outside a bundle is a passive index for that program. -/
namespace ThinMatmul.IntegralAlgebra.Initial
open SmoothOrders (needed lengthAt Reserved reservation)
open Population (ell r)
open SingleRun.Spare (reserved)
noncomputable section

variable {m n d p H : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

def partAction (d : ℕ) (a : List (Fin (2*d))) :
    RootSlices.Piece (reserved n d) (reservation n (2^n)) (K R.1) a :=
  if fit : a.length * (n+1) ≤ d*ell n^2 then applyBundle R fit else id

variable (G : MultiState.Config (2*d)) (side : ∀ i, (G.factors i).output = .x)
  (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d)

include side hn hd in
theorem part_correct (a : List (Fin (2*d))) (ha : a ∈ pieces n d) :
    RootSlices.Action (fun k x w => (rootTransform R).weight (G.factors k) .x x.val w.val)
      a (partAction R d a) := by
  have fit := short hn hd a ha
  rw [partAction,dite_eq_left fit]
  let U : MultiState.Config a.length := ⟨1,1,1,1,G.factors ∘ a.get⟩
  intro i j x w z
  exact wiring_mul R fit U (fun k => side (a.get k)) z i j x w

include side hn hd in
theorem run_parts (i j : Fin (reserved n d))
    (x w : Fin (2*d) → Fin (reservation n (2^n))) (z : K R.1) :
    RootSlices.run (partAction R d) (pieces n d) (RootSlices.point i x z) (j,w) =
      z * (MultiTensor.delta i j * PackedFourier.linear G (fun _ => rootTransform R)
        .x (Fin.val ∘ x) (Fin.val ∘ w)) := by
  rw [RootSlices.tensor _ _ _ (flat hn hd) (part_correct R G side hn hd),
    Interpolate.asList]
  rfl

end
end ThinMatmul.IntegralAlgebra.Initial
