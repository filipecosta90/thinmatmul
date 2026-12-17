import SeedOrders
import WindowView
import PowerRegGuard
import PowerStop

/-! A bound at the selected scale before suppressing the degree. Both
vector banks here have at least one step (the actual spare layers do). -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 5500
namespace ThinMatmul.BudgetTransfer.Flat
open Layer ShortListScale IntegralAlgebra SmoothOrders GroupedRect.Combine
open Cascade.Compile (Poly)
open Aspect.Scale (eraseSteps)
variable {n q t d I x y k m N C D : ℕ}

def viewBase (C D N : ℕ) := 2 + C*N + N^C + N^2456 + regBound C D N
def viewLimit (C D N : ℕ) := Tabulate.cost (viewBase C D N)

theorem viewLimit_poly (C D : ℕ) : Poly (viewLimit C D) := by
  have u : Poly (viewBase C D) :=
    ((((Poly.constant 2).add ((Poly.constant C).mul Poly.linear)).add
      (Poly.linear.power C)).add (Poly.linear.power 2456)).add (regBound_poly C D)
  let c := Poly.constant
  let port := u.mul (((((c 8).mul u).add (c 16))).add (c 12))
  let line := ((((c 2).mul u).add (c 4)).add (u.mul (c 14))).add (c 8)
  let row := (((u.add (c 1)).mul (line.add (c 8))).add u).add (c 12)
  let code := u.mul ((u.mul (row.add (c 12))).add (c 8))
  let test := ((u.mul (u.add (c 16))).add (u.mul (c 12))).add (c 16)
  exact ((((c 6).mul port).add ((c 3).mul code)).add
    (u.mul (test.add (c 8)))).add ((c 32).mul (u.add (c 1)))

theorem pageView_poly (C D : ℕ) : Poly (fun N => viewLimit C D (8*N)) := by
  obtain ⟨p,h⟩ := viewLimit_poly C D
  obtain ⟨r,g⟩ := ((((Poly.constant 8).mul Poly.linear).add (Poly.constant 2)).power p)
  exact ⟨r,fun N => (h (8*N)).trans (g N)⟩

private theorem bank {b f l a : ℕ} (hb : 0 < b) (hl : 0 < l)
    (h : b*(3*(f+1)*l) ≤ a) : b ≤ a ∧ f ≤ a ∧ l ≤ a := by
  have e : 0 < 3*(f+1) := Nat.mul_pos (by decide) (by omega)
  have g := (Nat.le_mul_of_pos_left _ hb).trans h
  refine ⟨(Nat.le_mul_of_pos_right _ (Nat.mul_pos e hl)).trans h,?_,
    (Nat.le_mul_of_pos_left _ e).trans g⟩
  exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans
    ((Nat.le_mul_of_pos_right _ hl).trans g))

theorem View.small (w : View I x y k m) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : w.extract.Valid n d C)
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
  obtain ⟨_,_,pu,pv⟩ := a.positive h s
  have yle : a.Y.length = w.Y.length := by
    simp only [a,Data.Y,extract,read,store,List.length_map,eraseSteps]
  have zle : a.Z.length = w.Z.length := by
    simp only [a,Data.Z,extract,read,store,List.length_map,eraseSteps]
  rw [yle,zle] at total
  obtain ⟨u,q',ys⟩ := bank (a:=viewBase C D N) (f:=a.Q) pu posY (by omega)
  obtain ⟨v,b',zs⟩ := bank (a:=viewBase C D N) (f:=a.B) pv posZ (by omega)
  have area' := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (hi.trans avail)
  have reg : regBound C D N ≤ viewBase C D N := Nat.le_add_left _ _
  have slots : a.s ≤ N^(D+(D+D)+4*C+1) := by
    have slots := (Nat.le_self_pow t0.ne' _).trans (a.slots_room h p sm sizes)
    simpa only [Data.layout,Schedule.size_fin] using
      (FixedTests.fits a.layout.slots).trans slots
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
  · have b := (a.interval_bounds h hn hc small.1).1
    simp only [a,Data.bs,extract,List.length_map] at b
    exact b.trans (by unfold viewBase;omega)
  · exact (rank_bound h.hm).trans (size.trans (small.2.trans (by unfold viewBase;omega)))

def View.receipt (w : View I x y k m) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : w.extract.Valid n d C)
    (fit : 2^(n*q) ≤ N) (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (posY : 0 < w.Y.length) (posZ : 0 < w.Z.length) :
    Sweep.Trial.Run w.extract (viewLimit C D N) :=
  w.priced (w.small hn hc p s size h fit sizes posY posZ)

end ThinMatmul.BudgetTransfer.Flat
