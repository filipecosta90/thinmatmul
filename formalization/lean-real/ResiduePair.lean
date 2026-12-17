import ResidueSyntax

/-! Two applications of the forward matrix reverse the index and
multiply by q. Two applications of its inverse reverse the index and
multiply by the inverse of q. This removes the branching in the
computation of entries of powers on the first axis. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.IntegralAlgebra.Modular
open SpareCopies Fourier
attribute [local instance] Lean.Grind.Semiring.natCast
section
variable {R : Type} [Lean.Grind.CommRing R] {q : ℕ}

theorem reverse_pair (A : Iso R (Fin q)) (n : ℕ) (x : Fin q → R) :
    (A.power (n+1)).g x = A.g ((A.power n).g x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (A.g x)

theorem forward_delta (z : R) (i j : Fin q) :
    F z (Layer.delta j) i = entry z i j := by
  refine Eq.trans ?_ ((Panel.total_delta _ (List.nodup_finRange q) j
    (entry z i j)).trans (ite_eq_left (List.mem_finRange _)))
  unfold F
  apply Panel.total_congr
  intro k _
  by_cases e : k = j
  · subst k
    simp [Layer.delta,Lean.Grind.Semiring.mul_one]
  · simp [Layer.delta,e,Ne.symm e,Lean.Grind.Semiring.mul_zero]

end

variable {M : ℕ} (hm : 0 < M) (p : Part M)

def unitPart : K hm := (extension hm).c * ((M/p.size:ℕ):K hm)

theorem pair_up (x : Fin p.size → K hm) (i : Fin p.size) :
    (matrix hm p).f ((matrix hm p).f x) i = (p.size:K hm) * x (J i) :=
  square (IntegralLayers.FourierPower.principal (extension hm).h (principal p)) x i

theorem pair_down (x : Fin p.size → K hm) (i : Fin p.size) :
    (matrix hm p).g ((matrix hm p).g x) i = unitPart hm p * x (J i) := by
  change unitPart hm p * (matrix hm p).f ((matrix hm p).g x) (J i) = _
  rw [(matrix hm p).fg]

end ThinMatmul.IntegralAlgebra.Modular
