import TiltDirect
import RawTotal
import TiltFactoryView

/-! Nonempty physical lists follow directly from a diagonal coefficient
in the integer identity, also when one of the auxiliary layers is empty. -/
set_option autoImplicit false
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralAlgebra GroupedCopies OuterBlocks MultiTensor
open GroupedRect.Combine
variable {I x y k m n d C M : ℕ}

theorem Data.wide_positive (a : Data I x y k m) (h : a.WideValid n d C M) (fit : Fits I x y k) :
    0 < a.r ∧ 0 < a.j ∧ 0 < a.u ∧ 0 < a.v := by
  let id : Fin I := ⟨0,fit.copies⟩
  let u : Fin x := ⟨0,fit.nonempty.trans_le (le_min_iff.mp fit.fits).1⟩
  let v : Fin y := ⟨0,fit.nonempty.trans_le (le_min_iff.mp fit.fits).2⟩
  let w : Fin k := ⟨0,fit.nonempty⟩
  have r : 0 < a.r := by
    by_contra! he
    have eq := h.single (id,u,v) (id,v,w) (id,u,w)
    have ee : (tower m).D.embed 0 = (tower m).D.embed ((m^a.exponent:ℕ):ℤ) := by
      have nil : List.finRange a.r = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_finRange];omega)
      simp [PowerDigits.single, PowerDigits.wire, Schedule.fin, ScanCircuit.sumOn, nil,
        Target, simultaneous, Tensor.prod, diag, OuterBlocks.matrix, delta] at eq
      rw [(tower m).D.embed_zero]
      exact eq
    have z := congrArg ((tower m).D.coord (tower m).D.index) ee
    rw [(tower m).D.retract,(tower m).D.retract] at z
    exact (Int.ofNat_ne_zero.mpr (pow_ne_zero _ h.hm.ne')) z.symm
  let i := a.ports ⟨0,r⟩
  have pad := h.pad
  simp only [layout,Schedule.size,Schedule.fin,List.length_finRange] at pad
  exact ⟨r,Nat.pos_of_mul_pos_right (i.1.pos.trans_le pad),i.2.1.pos,i.2.2.pos⟩

end ThinMatmul.BudgetTransfer.Flat
