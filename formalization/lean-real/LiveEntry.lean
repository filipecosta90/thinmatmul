import LiveStation

/-! Single entries of a compiled time layer. A layer leaves the
outside label and each monomial residue unchanged. -/
namespace ThinMatmul.LiveChart
open IntegralAlgebra
open ReaderPolicy
open SpareCopies (Linear Op Vec plus scale)
open ChainRows.Prefix.Machine
open BlockVariance (Reader)
open BlockVariance.Reader (roots Space Cursor)
open PackedHistory (History execute)
open PackedBranch.Parallel.Physical (basis)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n r : ℕ} {X : Type} {g : X → ℝ} (hm : 0 < m)
  (W : WindowData (E m) n r g) (v : Payload)

variable (s : Schedule X) (t : ℕ)
theorem operator_entry (k : W.X) (w : History (W.setup k).batches)
    (x y : Space (W.readers k)) [DecidableEq (Space (W.readers k))] :
    operator hm W (execute (W.setup k).policy w) s t (basis (some (W.part.put k x))) (W.part.put k y) =
      (extension hm).h.map (((W.setup k).layer ((W.setup k).canonical w) t) (Layer.delta x) y) := by
  have eq : Layer.delta (K:=E m) (W.part.put k x) ∘ W.part.put k = Layer.delta x := by
    funext z
    have same : W.part.put k z = W.part.put k x ↔ z = x := by
      constructor
      · intro e
        have a := congrArg W.part.get e
        rw [W.part.left,W.part.left] at a
        exact eq_of_heq (Sigma.mk.inj a).2
      exact congrArg _
    simp only [Function.comp_apply,Layer.delta,same]
  unfold operator
  rw [lift_delta hm s _ (simultaneous_linear ..)]
  apply congrArg
  have h := W.part.restrict (localOp W (execute (W.setup k).policy w) t)
    (Layer.delta (W.part.put k x)) k
  rw [eq] at h
  exact (congrFun h y).trans (by simp only [localOp,playback_at])

theorem operator_off (k l : W.X) (ne : k ≠ l)
    (x : Space (W.readers k)) (y : Space (W.readers l)) :
    operator hm W v s t (basis (some (W.part.put k x))) (W.part.put l y) = 0 := by
  have eq : Layer.delta (K:=E m) (W.part.put k x) ∘ W.part.put l = fun _ => 0 := by
    funext z
    apply ite_eq_right
    intro e
    have a := congrArg W.part.get e
    rw [W.part.left,W.part.left] at a
    exact ne (Sigma.mk.inj a).1.symm
  unfold operator
  rw [lift_delta hm s _ (simultaneous_linear ..),← (extension hm).h.zero]
  apply congrArg
  have h := W.part.restrict (localOp W v t) (Layer.delta (W.part.put k x)) l
  have lin : Linear (localOp W v t l) := Setup.layer_linear ..
  rw [eq,lin.zero] at h
  exact congrFun h y

end
end ThinMatmul.LiveChart
