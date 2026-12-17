import ResidueBridge

/-! The signed-entry invariant of the short transforms supplies a
small expression for every coefficient, including swaps and negated
butterfly entries. The sign adds at most one gate. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr
open IntegralLayers (Coeff)
open Initial
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M h : ℕ} {hm : 0 < M}

theorem atom {x : K hm} (a : Initial.Atomic hm h x) :
    ∃ e : Expr M, e.size ≤ axisSize M h ∧ e.eval hm = (M:K hm)^h * x := by
  rcases a with rfl|⟨p,n,le,i,j,rfl|rfl⟩
  · refine ⟨amplify (.int 1) h,?_,?_⟩
    · have b := size_amplify (.int (M:=M) 1) h
      have e : (int (M:=M) 1).size = 1 := by simp [size]
      unfold axisSize
      omega
    · rw [amplify_eq,eval,(tower M).D.embed_one,(extension hm).h.one]
  · refine ⟨cleared p false n h i j,clear_size p false le i j hm,?_⟩
    rw [cleared_eq hm p false le, IntegralAlgebra.clear]
    rfl
  · refine ⟨cleared p true n h i j,clear_size p true le i j hm,?_⟩
    rw [cleared_eq hm p true le, IntegralAlgebra.clear]
    rfl

theorem expression {x : K hm} (a : Light hm h x) :
    ∃ e : Expr M, e.size ≤ axisSize M h+1 ∧ e.eval hm = (M:K hm)^h * x := by
  obtain ⟨_,_,_,ax|nx⟩ := a
  · obtain ⟨e,short,ok⟩ := atom ax
    exact ⟨e,by omega,ok⟩
  · obtain ⟨e,short,ok⟩ := atom nx
    refine ⟨.neg e,by rw [size];omega,?_⟩
    rw [eval,ok]
    have law {R : Type} [Lean.Grind.CommRing R] (u v : R) : -(u * -v) = u * v := by grind
    exact law ((M:K hm)^h) x

theorem answers {x : K hm} (a : Light hm h x)
    (ok : PackedFourier.X.Clears (extension hm).h (M:E M) h x) :
    ∃ e : Expr M, e.size ≤ axisSize M h+1 ∧
      Answers hm (M*(3*h)) e (Initial.Replay.recover x ok).cleared := by
  obtain ⟨e,short,eq⟩ := expression a
  refine ⟨e,short,?_,?_⟩
  · rw [eq,Coeff.eq,IntegralLayers.FourierPower.cast]
    rfl
  · rw [Initial.Replay.recover_eq,pow_mul]
    exact a.fixed.weaken (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

end ThinMatmul.IntegralAlgebra.Modular.Expr
