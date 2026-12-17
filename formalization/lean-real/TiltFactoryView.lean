import TiltFactoryDimensions
import WindowViewLimit

/-! A retained unpowered record has bounded slots and a bounded
number of edges, even at maximal admissible tilt. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
namespace ThinMatmul.BudgetTransfer.Flat
open Layer ShortListScale IntegralAlgebra SmoothOrders GroupedRect.Combine
open Aspect.Scale (eraseSteps)
open private bank from WindowViewLimit
variable {n q t d I x y k m N C D M : ℕ}

theorem Data.wide_slots (a : Data I x y k m) (h : a.WideValid n d C M)
    (hn : 513 ≤ n) (hm : M^2 ≤ n) (hc : 40080 ≤ C)
    (p : WideList.Parameters n (Φ n) q t d) (small : 2^q ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D) :
    a.s^t ≤ N^(D+(D+D)+C) := by
  have upper := h.pad.trans (Nat.mul_le_mul_right _ h.fits)
  rw [Data.layout,Schedule.size_fin] at upper
  apply (Nat.pow_le_pow_left upper t).trans
  rw [pow_add,pow_add,pow_add,mul_pow,mul_pow,mul_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul sizes.1 (Nat.mul_le_mul sizes.2.1 sizes.2.2))
    (Tilt.pad_power h.growth hm hn hc p small)

theorem View.wide_small (w : View I x y k m) (hn : 513 ≤ n) (hm : M^2 ≤ n) (hc : 40080 ≤ C)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : w.extract.WideValid n d C M) (blank : w.bands = [])
    (fit : 2^(n*q) ≤ N) (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (posY : 0 < w.Y.length) (posZ : 0 < w.Z.length) :
    w.Small (viewBase C D N) := by
  let a := w.extract
  have t0 := p.positive.2.1
  have dq : d ≤ q := by
    rw [p.length]
    exact (ScanCost.cutoff_le_iff t0).mpr (Nat.le_mul_of_pos_right _ t0)
  have lo : I*(x*y) ≤ N^(D+(D+D)) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul ((Nat.le_self_pow t0.ne' _).trans sizes.1)
      (Nat.mul_le_mul ((Nat.le_self_pow t0.ne' _).trans sizes.2.1)
        ((Nat.le_self_pow t0.ne' _).trans sizes.2.2))
  have sm := (guarded_power p fit).1
  have hi : I*(x*y)*2^(C*d) ≤ rankBound C D N := by
    rw [rankBound,pow_add,mul_comm C,pow_mul]
    refine Nat.mul_le_mul lo ((Nat.pow_le_pow_left
      ((Nat.pow_le_pow_right (by decide) dq).trans sm) _).trans ?_)
    exact Nat.pow_le_pow_right ((Nat.two_pow_pos _).trans_le sm) (by omega)
  have small := Sweep.room hn (p.shapes.1)
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left n dq)).trans fit)
  have sum : I*(y*k)+Sparse.vectorCost a.rightSlots a.Q a.Y.length+
      (a.r+Sparse.vectorCost a.outputSlots a.B a.Z.length) ≤ rankBound C D N := by
    have eq : factor C d = ((2^(C*d):ℕ):ℝ) := by
      rw [factor,← Nat.cast_mul,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
    have top := h.work
    rw [area,eq] at top
    apply le_trans _ hi
    exact_mod_cast top
  have avail : rankBound C D N ≤ viewBase C D N := by unfold viewBase regBound;omega
  have total := sum.trans avail
  simp only [Sparse.vectorCost,Data.rightSlots,Data.outputSlots,Schedule.size_fin] at total
  let id : Fin I := ⟨0,s.copies⟩
  let x0 : Fin x := ⟨0,s.nonempty.trans_le (le_min_iff.mp s.fits).1⟩
  let y0 : Fin y := ⟨0,s.nonempty.trans_le (le_min_iff.mp s.fits).2⟩
  let k0 : Fin k := ⟨0,s.nonempty⟩
  have pu : 0 < a.u := (a.loadY (id,y0,k0)).pos
  have pv : 0 < a.v := (a.loadZ (id,x0,k0)).pos
  have yle : a.Y.length = w.Y.length := by
    simp only [a,Data.Y,extract,read,store,List.length_map,eraseSteps]
  have zle : a.Z.length = w.Z.length := by
    simp only [a,Data.Z,extract,read,store,List.length_map,eraseSteps]
  rw [yle,zle] at total
  obtain ⟨u,q',ys⟩ := bank (a:=viewBase C D N) (f:=a.Q) pu posY (by omega)
  obtain ⟨v,b',zs⟩ := bank (a:=viewBase C D N) (f:=a.B) pv posZ (by omega)
  have area' := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (hi.trans avail)
  have reg : regBound C D N ≤ viewBase C D N := Nat.le_add_left _ _
  have slots : a.s ≤ N^(D+(D+D)+4*C+1) :=
    ((Nat.le_self_pow t0.ne' _).trans (a.wide_slots h hn hm hc p sm sizes)).trans
      (Nat.pow_le_pow_right ((Nat.two_pow_pos _).trans_le sm) (by omega))
  have dep : n^C ≤ viewBase C D N := (Nat.pow_le_pow_left small.1 C).trans
    (by unfold viewBase;omega)
  refine ⟨?_,?_,u,v,h.fan.trans dep,q',b',?_,ys,zs,?_,?_,?_,?_,?_⟩
  · have f := h.fits.trans area'
    simpa only [Data.layout,Schedule.size_fin,extract] using f
  · exact slots.trans (by unfold viewBase regBound;omega)
  · simpa only [Data.X,extract,read,store,List.length_map,eraseSteps] using h.steps.trans dep
  · change a.r ≤ _;omega
  · simp only [GroupedRect.Combine.blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size];omega
  · simp only [GroupedRect.Combine.blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_min_iff.mp s.fits).2)).trans area'
  · rw [blank]; exact Nat.zero_le _
  · exact (rank_bound h.hm).trans (size.trans (small.2.trans (by unfold viewBase;omega)))

end ThinMatmul.BudgetTransfer.Flat
