import WindowFile
import PowerPrecise

/-! All dimensions and all payload fields are small on a retained page.
Every program accepted by the interface is covered, even if it contains
bands with an out-of-range lower endpoint. -/
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2100000
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra ShortListScale SmoothOrders Writing
open Aspect.Scale (eraseSteps)
open GroupedRect.Combine
open private page_small viewOf value stamp stamp_ok from WindowReceipt
variable {I x y k m n d N D L C t M : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}

theorem View.ready (w : View I x y k m) (small : w.Small M)
    (h : w.extract.Valid n d C) (base : Fits I x y k)
    (cap : bitCap n C ≤ M) (lim : n^C ≤ M) (wt : C*n ≤ M) :
    Ready w.extract.trim M := by
  have pad : w.extract.D ≤ M*M := by
    have one : Real.exp 1 ≤ 4 := by
      have low := Real.add_one_le_exp (-(1/2:ℝ))
      rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at low
      norm_num at low
      have eq : Real.exp 1 = Real.exp (1/2)*Real.exp (1/2) := by rw [← Real.exp_add];norm_num
      rw [eq];nlinarith [Real.exp_pos (1/2)]
    refine le_trans ?_ (Nat.mul_le_mul cap cap)
    have bd := pow_le_pow_left₀ (Real.exp_pos _).le one (C*Φ n)
    rw [← Real.exp_nat_mul,mul_one,Nat.cast_mul] at bd
    rw [bitCap,← pow_two,← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
    exact_mod_cast h.growth.trans bd
  have inp : I*(y*k) ≤ M := by
    simpa only [blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size] using small.ys
  have out : I*(x*k) ≤ M := by
    simpa only [blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size] using small.zs
  have cp := base.copies
  have kp := base.nonempty
  have yp := kp.trans_le (le_min_iff.mp base.fits).2
  refine ⟨small.j,small.s,small.u,small.v,small.r,small.P,small.Q,small.B,
    pad.trans (by omega),h.scale.trans cap,?_,?_,?_,
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos yp kp)).trans inp,
    (Nat.le_mul_of_pos_right _ kp).trans ((Nat.le_mul_of_pos_left _ cp).trans out),
    (Nat.le_mul_of_pos_right _ kp).trans ((Nat.le_mul_of_pos_left _ cp).trans inp),
    small.ys,small.zs,?_,?_,small.dim,?_⟩
  · simpa only [Data.trim,extract,store,eraseSteps,List.length_map] using small.X
  · simpa only [Data.trim,extract,store,eraseSteps,List.length_map] using small.Y
  · simpa only [Data.trim,extract,store,eraseSteps,List.length_map] using small.Z
  · simpa only [Data.trim,extract,List.length_map] using small.tests
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    have stop : c.hi ≤ M := (h.last (RationalStop.real c.band)
      (List.mem_map_of_mem (List.mem_map_of_mem hc))).trans (h.steps.trans lim)
    have tax := (w.extract.tau_bound h c.band (List.mem_map_of_mem hc)).trans wt
    refine ⟨(min_le_right _ _).trans (Nat.succ_le_succ stop),stop,tax,?_⟩
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
    simpa only [Mask.trim,capture,List.length_map,List.length_range,eraseSteps] using small.X
  · rw [Data.payload_trim]
    exact w.values_height small h cap lim

private theorem moved {I' x' y' k' m' : ℕ}
    (e : {a : Data I x y k m // a.Valid n d C} = {a : Data I' x' y' k' m' // a.Valid n d C})
    (b : {a : Data I' x' y' k' m' // a.Valid n d C}) (ie : I = I') (xe : x = x')
    (ye : y = y') (ke : k = k') (me : m = m') :
    Ready (e.mpr b).val.trim M = Ready b.val.trim M := by
  subst I' x' y' k' m';rfl

private theorem stamp_ready (i : choices n)
    (a : Data (actualCopies L (script hn d j)) (RunLoans.final L (script hn d j) 1)
      (RunLoans.final L (script hn d j) 2) (RunLoans.final L (script hn d j) 0)
        (IntegralPlain.chosen (script hn d j) i))
    (h : a.Valid n d (scaleCost L)) :
    Ready (stamp i a h).val.trim M = Ready a.trim M := by
  unfold stamp
  dsimp only [id]
  refine (moved _ _ rfl (side_eq L (script hn d j) 1)
    (side_eq L (script hn d j) 2) (side_eq L (script hn d j) 0) rfl).trans ?_
  refine moved _ _ rfl rfl rfl rfl ?_
  exact congrFun (get_record (primes n) (IntegralPlain.chosen (script hn d j))) i

theorem Paid.storage (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)
    (u : Kits hl (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)
      (h.job j.val j.property _ (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)) i) :
    Ready (emit hl _ _ _ i u).val.trim (viewBase (scaleCost L) D (8*N)) := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let g := h.job j.val j.property _ hd hu
  let w := viewOf hl hd hu g i u
  have valid : w.extract.Valid n (depth a) (scaleCost L) := by
    rw [show w.extract = _ from value hl hd hu g i u]
    exact render_valid hl hd hu g i u
  have cap : bitCap n (scaleCost L) ≤ (8*N)^(scaleCost L) := by
    have le := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (hd.trans (Nat.le_mul_of_pos_left _ ((show 0 < 513 by decide).trans_le h.large)))).trans
        (page_budget h.large a)
    rw [bitCap,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left le _
  have sn := (Sweep.room h.large hd (page_budget h.large a)).1
  have lim := Nat.pow_le_pow_left sn (scaleCost L)
  have wt := Nat.mul_le_mul_left (scaleCost L) sn
  have fit := ((h.ready hl).choose_spec.2.2 j.val j.property _ hd hu).1.fits
  simp only [description] at fit
  have ok := w.ready (page_small h hl deg j a i u) valid fit
    (cap.trans (by unfold viewBase;omega)) (lim.trans (by unfold viewBase;omega))
    (wt.trans (by unfold viewBase;omega))
  erw [← stamp_ok hl hd hu g i u,stamp_ready,← value hl hd hu g i u]
  exact ok

end ThinMatmul.BudgetTransfer.Flat
